import Target
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open SimpleGraph

theorem degree_two_reduction_vertex_count {n m : ℕ}
    {G : CubicMultigraph n} {H : CubicMultigraph m} {D : Finset (Fin G.edgeCount)}
    (hloop : mgLoopless G) (hcubic : mgCubic G) (hmatch : mgMatching G D)
    (R : DegreeTwoReduction G D H) :
    n = m + 2 * D.card := by
  classical
  let V : Finset (Fin n) := D.biUnion fun e => (G.endpoints e).toFinset
  have hdisj : (D : Set (Fin G.edgeCount)).PairwiseDisjoint
      (fun e => (G.endpoints e).toFinset) := by
    intro e he f hf hne
    change Disjoint (G.endpoints e).toFinset (G.endpoints f).toFinset
    rw [Finset.disjoint_left]
    intro v hve hvf
    exact hne (hmatch e he f hf v (by simpa using hve) (by simpa using hvf))
  have hV : V.card = 2 * D.card := by
    dsimp [V]
    rw [Finset.card_biUnion hdisj]
    simp_rw [Sym2.card_toFinset_of_not_isDiag _ (hloop _)]
    simp [Nat.mul_comm]
  have hmem (v : Fin n) : v ∈ V ↔ ∃ e ∈ D, v ∈ G.endpoints e := by
    simp [V]
  have hdegree (v : Fin n) : mgRetainedDegree G D v = 3 ↔ v ∉ V := by
    let F : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => v ∈ G.endpoints e)
    have hcard : F.card = 3 := hcubic v
    have hfilter : mgRetainedDegree G D v = (F.filter (· ∉ D)).card := by
      unfold mgRetainedDegree
      congr 1
      ext e
      simp [F, and_comm]
    rw [hfilter]
    constructor
    · intro hd hv
      obtain ⟨e, he, hv⟩ := (hmem v).mp hv
      have hlt : (F.filter (· ∉ D)).card < F.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have hef : e ∈ F := by simp [F, hv]
        have hen : e ∉ F.filter (· ∉ D) := by simp [he]
        exact hen (heq.symm ▸ hef)
      omega
    · intro hv
      have hf : F.filter (· ∉ D) = F := by
        apply Finset.filter_eq_self.mpr
        intro e he heD
        exact hv ((hmem v).mpr ⟨e, heD, (Finset.mem_filter.mp he).2⟩)
      rw [hf]
      exact hcard
  have hm : m = Vᶜ.card := by
    have hcard := Fintype.card_congr R.retainedVertex
    rw [Fintype.card_fin, Fintype.card_subtype] at hcard
    have hf : Finset.univ.filter (fun v => mgRetainedDegree G D v = 3) = Vᶜ := by
      ext v
      simp [hdegree]
    simpa [hf] using hcard
  have htotal : Vᶜ.card + V.card = n := by
    simp
  omega

private def firstRouteIndex {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (R : DegreeTwoReduction G D H) (j : Fin H.edgeCount) :
    Fin (R.route j).length :=
  ⟨0, (R.route j).positive⟩

private def firstRouteEdge {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (R : DegreeTwoReduction G D H) (j : Fin H.edgeCount) : Fin G.edgeCount :=
  (R.route j).edge (firstRouteIndex R j)

private theorem first_route_edge_injective {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (R : DegreeTwoReduction G D H) : Function.Injective (firstRouteEdge R) := by
  intro j k hjk
  obtain ⟨position, _, hunique⟩ :=
    R.partition (firstRouteEdge R j) (R.usesRetainedEdges j (firstRouteIndex R j))
  have hj := hunique ⟨j, firstRouteIndex R j⟩ rfl
  have hk := hunique ⟨k, firstRouteIndex R k⟩ hjk.symm
  exact congrArg Sigma.fst (hj.trans hk.symm)

private theorem endpoints_single_edge_route {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (R : DegreeTwoReduction G D H) (j : Fin H.edgeCount)
    (h : ¬ mgShortcut R j) :
    G.endpoints (firstRouteEdge R j) =
      Sym2.map (fun v => (R.retainedVertex v).val) (H.endpoints j) := by
  have hpos := (R.route j).positive
  have hlen : (R.route j).length = 1 := by
    unfold mgShortcut at h
    omega
  have hzero : (firstRouteIndex R j).castSucc = 0 := Fin.ext rfl
  have hlast : (firstRouteIndex R j).succ = Fin.last (R.route j).length := by
    apply Fin.ext
    simpa [firstRouteIndex] using hlen.symm
  unfold firstRouteEdge
  rw [(R.route j).follows, hzero, hlast, R.endpointsAgree]

private theorem retained_vertex_avoids_deleted_edges {n : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} (hG : mgCubic G) {v : Fin n}
    (hv : mgRetainedDegree G D v = 3) {e : Fin G.edgeCount} (he : e ∈ D) :
    v ∉ G.endpoints e := by
  classical
  let allEdges : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => v ∈ G.endpoints e)
  let keptEdges : Finset (Fin G.edgeCount) :=
    Finset.univ.filter (fun e => e ∉ D ∧ v ∈ G.endpoints e)
  have hsub : keptEdges ⊆ allEdges := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
  have hcard : allEdges.card ≤ keptEdges.card := by
    change mgDegree G v ≤ mgRetainedDegree G D v
    rw [hG v, hv]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  intro heV
  have hk : e ∈ keptEdges := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heV⟩
  exact (Finset.mem_filter.mp hk).2.1 he

theorem matching_lift_selection {n m : ℕ} {G : CubicMultigraph n}
    {D F : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    {N P : Finset (Fin H.edgeCount)}
    (hG : mgCubic G) (hD : mgMatching G D) (hFD : Disjoint F D)
    (R : DegreeTwoReduction G D H)
    (hP : ∀ e, e ∈ P ↔ mgShortcut R e ∨ ∃ f ∈ F, mgRouteContains R e f)
    (hN : mgMatching H N) (hPN : Disjoint P N) :
    let M := N.image (firstRouteEdge R) ∪ D
    mgMatching G M ∧ Disjoint F M ∧ M.card = N.card + D.card := by
  classical
  let J := N.image (firstRouteEdge R)
  have hJN : ∀ e ∈ J, ∃ j ∈ N, e = firstRouteEdge R j := by
    intro e he
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp he
    exact ⟨j, hj, heq.symm⟩
  have hnotP : ∀ j ∈ N, j ∉ P := fun j hj hp => Finset.disjoint_left.mp hPN hp hj
  have hsingle : ∀ j ∈ N, ¬ mgShortcut R j :=
    fun j hj hs => hnotP j hj ((hP j).mpr (Or.inl hs))
  have hsafe : ∀ e ∈ J, e ∉ D := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := hJN e he
    exact R.usesRetainedEdges j (firstRouteIndex R j)
  have hJdisj : Disjoint J D := Finset.disjoint_left.mpr hsafe
  have hvertices : ∀ e ∈ J, ∀ v ∈ G.endpoints e, mgRetainedDegree G D v = 3 := by
    intro e he v hv
    obtain ⟨j, hj, rfl⟩ := hJN e he
    rw [endpoints_single_edge_route R j (hsingle j hj)] at hv
    obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp hv
    exact (R.retainedVertex u).property
  change mgMatching G (J ∪ D) ∧ Disjoint F (J ∪ D) ∧ (J ∪ D).card = N.card + D.card
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf v hve hvf
    rcases Finset.mem_union.mp he with heJ | heD
    · rcases Finset.mem_union.mp hf with hfJ | hfD
      · obtain ⟨j, hj, rfl⟩ := hJN e heJ
        obtain ⟨k, hk, rfl⟩ := hJN f hfJ
        rw [endpoints_single_edge_route R j (hsingle j hj)] at hve
        rw [endpoints_single_edge_route R k (hsingle k hk)] at hvf
        obtain ⟨a, ha, hva⟩ := Sym2.mem_map.mp hve
        obtain ⟨b, hb, hvb⟩ := Sym2.mem_map.mp hvf
        have hab : a = b := R.retainedVertex.injective (Subtype.ext (hva.trans hvb.symm))
        subst b
        exact congrArg (firstRouteEdge R) (hN j hj k hk a ha hb)
      · exact False.elim (retained_vertex_avoids_deleted_edges hG (hvertices e heJ v hve) hfD hvf)
    · rcases Finset.mem_union.mp hf with hfJ | hfD
      · exact False.elim (retained_vertex_avoids_deleted_edges hG (hvertices f hfJ v hvf) heD hve)
      · exact hD e heD f hfD v hve hvf
  · apply Finset.disjoint_left.mpr
    intro e heF he
    rcases Finset.mem_union.mp he with heJ | heD
    · obtain ⟨j, hj, rfl⟩ := hJN e heJ
      exact hnotP j hj ((hP j).mpr
        (Or.inr ⟨firstRouteEdge R j, heF, firstRouteIndex R j, rfl⟩))
    · exact Finset.disjoint_left.mp hFD heF heD
  · rw [Finset.card_union_of_disjoint hJdisj]
    rw [Finset.card_image_of_injective N (first_route_edge_injective R)]

private theorem route_positions_injective {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (R : DegreeTwoReduction G D H) :
    Function.Injective (fun j : Σ j : Fin H.edgeCount, Fin (R.route j).length =>
      (R.route j.1).edge j.2) := by
  intro a b hab
  obtain ⟨_, _, huniq⟩ := R.partition ((R.route a.1).edge a.2)
    (R.usesRetainedEdges a.1 a.2)
  exact (huniq a rfl).trans (huniq b hab.symm).symm

private theorem retained_route_adjacent {n : ℕ} {G : CubicMultigraph n}
    (hloop : mgLoopless G) (S : Finset (Fin G.edgeCount)) (T : MultigraphRoute G)
    (j : Fin T.length) (hj : T.edge j ∉ S) :
    (mgRetainedGraph G S).Adj (T.vertex j.castSucc) (T.vertex j.succ) := by
  rw [mgRetainedGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨⟨T.edge j, hj, T.follows j⟩, ?_⟩
  intro heq
  apply hloop (T.edge j)
  rw [T.follows j, heq]
  simp

private theorem route_reachable_on_interval {n : ℕ} {G : CubicMultigraph n}
    (hloop : mgLoopless G) (S : Finset (Fin G.edgeCount)) (T : MultigraphRoute G)
    (a b : Fin (T.length + 1)) (horder : a.val ≤ b.val)
    (hkeep : ∀ j : Fin T.length, a.val ≤ j.val → j.val < b.val → T.edge j ∉ S) :
    (mgRetainedGraph G S).Reachable (T.vertex a) (T.vertex b) := by
  have H (k : ℕ) (hk : a.val ≤ k) : ∀ hb : k ≤ b.val,
      (mgRetainedGraph G S).Reachable (T.vertex a) (T.vertex ⟨k, by omega⟩) := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro hb
      exact SimpleGraph.Reachable.refl _
    | succ k hak ih =>
      intro hb
      let j : Fin T.length := ⟨k, by omega⟩
      exact (ih (by omega)).trans
        (retained_route_adjacent hloop S T j (hkeep j hak (by change k < b.val; omega))).reachable
  exact H b.val horder le_rfl

private theorem retained_vertex_image_reaches {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (R : DegreeTwoReduction G D H) (hloop : mgLoopless G)
    (S : Finset (Fin G.edgeCount)) (Q : Finset (Fin H.edgeCount))
    (hkeep : ∀ e, e ∉ Q → ∀ p, (R.route e).edge p ∉ S)
    {u v : Fin m} (h : (mgRetainedGraph H Q).Reachable u v) :
    (mgRetainedGraph G S).Reachable (R.retainedVertex u).val (R.retainedVertex v).val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih =>
    rw [mgRetainedGraph, SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨⟨e, heQ, he⟩, _⟩ := h
    have hpath := route_reachable_on_interval hloop S (R.route e) 0
      (Fin.last (R.route e).length) (by simp) (fun j _ _ => hkeep e heQ j)
    have hend := R.endpointsAgree e
    rw [he, Sym2.map_mk] at hend
    rcases Sym2.eq_iff.mp hend with h | h
    · exact (h.1.symm ▸ h.2.symm ▸ hpath).trans ih
    · exact (h.2.symm ▸ h.1.symm ▸ hpath.symm).trans ih

private theorem vertex_has_retained_edge {n : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} (hG : mgCubic G) (hD : mgMatching G D) (v : Fin n) :
    ∃ e, e ∉ D ∧ v ∈ G.endpoints e := by
  classical
  by_contra! h
  let A : Finset (Fin G.edgeCount) := Finset.univ.filter (fun e => v ∈ G.endpoints e)
  have hcard : A.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro e f he hf
    have heV := (Finset.mem_filter.mp he).2
    have hfV := (Finset.mem_filter.mp hf).2
    have heD : e ∈ D := by
      by_contra heD
      exact h e heD heV
    have hfD : f ∈ D := by
      by_contra hfD
      exact h f hfD hfV
    exact hD e heD f hfD v heV hfV
  change mgDegree G v ≤ 1 at hcard
  have h3 := hG v
  omega

private theorem vertex_occurs_on_route {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (R : DegreeTwoReduction G D H) (hG : mgCubic G) (hD : mgMatching G D) (v : Fin n) :
    ∃ (j : Fin H.edgeCount) (i : Fin ((R.route j).length + 1)), (R.route j).vertex i = v := by
  obtain ⟨e, heD, heV⟩ := vertex_has_retained_edge hG hD v
  obtain ⟨⟨j, i⟩, he, _⟩ := R.partition e heD
  change (R.route j).edge i = e at he
  rw [← he, (R.route j).follows i, Sym2.mem_iff] at heV
  exact heV.elim (fun h => ⟨j, i.castSucc, h.symm⟩) (fun h => ⟨j, i.succ, h.symm⟩)

private theorem route_start_and_finish_retained {n m : ℕ} {G : CubicMultigraph n}
    {D : Finset (Fin G.edgeCount)} {H : CubicMultigraph m}
    (R : DegreeTwoReduction G D H) (j : Fin H.edgeCount) :
    (∃ v, (R.retainedVertex v).val = (R.route j).vertex 0) ∧
    (∃ v, (R.retainedVertex v).val = (R.route j).vertex (Fin.last (R.route j).length)) := by
  have he := R.endpointsAgree j
  refine And.intro ?_ ?_
  · have hmem := Sym2.mem_mk_left ((R.route j).vertex 0)
      ((R.route j).vertex (Fin.last (R.route j).length))
    rw [← he] at hmem
    obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hmem
    exact ⟨v, hv⟩
  · have hmem := Sym2.mem_mk_right ((R.route j).vertex 0)
      ((R.route j).vertex (Fin.last (R.route j).length))
    rw [← he] at hmem
    obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hmem
    exact ⟨v, hv⟩

private theorem lift_connectivity_after_extra_deletion {n m : ℕ}
    {G : CubicMultigraph n} {H : CubicMultigraph m} {D : Finset (Fin G.edgeCount)}
    {N P : Finset (Fin H.edgeCount)}
    (R : DegreeTwoReduction G D H)
    (hloop : mgLoopless G) (hG : mgCubic G) (hD : mgMatching G D)
    (hprotect : ∀ j, mgShortcut R j → j ∈ P)
    (hN : mgAdmissible H P N)
    (extra : Finset (Fin G.edgeCount)) (hextra : extra.card ≤ 1) :
    (mgRetainedGraph G (extra ∪ (N.image (firstRouteEdge R) ∪ D))).Connected := by
  classical
  let S := extra ∪ (N.image (firstRouteEdge R) ∪ D)
  let B := Finset.univ.filter fun j : Fin H.edgeCount =>
    ∃ f ∈ extra, mgRouteContains R j f
  let Q := N ∪ B
  have hcardB : B.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro j k hj hk
    obtain ⟨e, he, a, ha⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨f, hf, b, hb⟩ := (Finset.mem_filter.mp hk).2
    have hef := Finset.card_le_one_iff.mp hextra he hf
    exact congrArg Sigma.fst
      (route_positions_injective R (a₁ := ⟨j, a⟩) (a₂ := ⟨k, b⟩)
        (ha.trans (hef.trans hb.symm)))
  have hconn : (mgRetainedGraph H Q).Connected := by
    by_cases hB : B = ∅
    · simpa [Q, hB] using hN.2.2.1
    · have hc : B.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
      change (mgRetainedGraph H (N ∪ B)).Connected
      rw [hj, Finset.union_singleton]
      by_cases hjN : j ∈ N
      · rw [Finset.insert_eq_of_mem hjN]
        exact hN.2.2.1
      · exact hN.2.2.2 j hjN
  have hexclude (j : Fin H.edgeCount) (hj : j ∉ N) (p : Fin (R.route j).length)
      (hp : (R.route j).edge p ∉ extra) : (R.route j).edge p ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with hh | hh
    · exact hp hh
    · rcases Finset.mem_union.mp hh with hh | hh
      · obtain ⟨k, hk, hkp⟩ := Finset.mem_image.mp hh
        have heq : k = j := congrArg Sigma.fst
          (route_positions_injective R
            (a₁ := ⟨k, firstRouteIndex R k⟩) (a₂ := ⟨j, p⟩) hkp)
        exact hj (heq ▸ hk)
      · exact R.usesRetainedEdges j p hh
  have hkeep (j : Fin H.edgeCount) (hj : j ∉ Q) (p : Fin (R.route j).length) :
      (R.route j).edge p ∉ S := by
    apply hexclude j (fun h => hj (Finset.mem_union_left B h)) p
    intro hp
    apply hj
    apply Finset.mem_union_right N
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (R.route j).edge p, hp, p, rfl⟩
  have hattach (v : Fin n) : ∃ u : Fin m,
      (mgRetainedGraph G S).Reachable v (R.retainedVertex u).val := by
    obtain ⟨j, i, rfl⟩ := vertex_occurs_on_route R hG hD v
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := route_start_and_finish_retained R j
    by_cases hj : j ∈ N
    · have hshort : ¬ mgShortcut R j := fun hs =>
        (Finset.disjoint_left.mp hN.2.1) (hprotect j hs) hj
      have hlen : (R.route j).length = 1 := by
        have hpos := (R.route j).positive
        unfold mgShortcut at hshort
        omega
      have hi : i.val = 0 ∨ i.val = (R.route j).length := by omega
      rcases hi with hi | hi
      · have : i = 0 := Fin.ext hi
        rw [this, ← hu]
        exact ⟨u, SimpleGraph.Reachable.refl _⟩
      · have : i = Fin.last (R.route j).length := Fin.ext hi
        rw [this, ← hw]
        exact ⟨w, SimpleGraph.Reachable.refl _⟩
    · by_cases hcut : ∃ p : Fin (R.route j).length, (R.route j).edge p ∈ extra
      · obtain ⟨cut, hcut⟩ := hcut
        have hunique (p : Fin (R.route j).length) (hp : (R.route j).edge p ∈ extra) :
            p.val = cut.val := by
          have he := Finset.card_le_one_iff.mp hextra hp hcut
          exact congrArg (fun pos : Σ j : Fin H.edgeCount, Fin (R.route j).length =>
            pos.2.val) (route_positions_injective R (a₁ := ⟨j, p⟩) (a₂ := ⟨j, cut⟩) he)
        by_cases hi : i.val ≤ cut.val
        · refine ⟨u, ?_⟩
          rw [hu]
          apply SimpleGraph.Reachable.symm
          refine route_reachable_on_interval hloop S (R.route j) 0 i (by simp) ?_
          intro p _ hp
          apply hexclude j hj p
          intro he
          have := hunique p he
          omega
        · refine ⟨w, ?_⟩
          rw [hw]
          refine route_reachable_on_interval hloop S (R.route j) i
            (Fin.last (R.route j).length) (by simp; omega) ?_
          intro p hp _
          apply hexclude j hj p
          intro he
          have := hunique p he
          omega
      · refine ⟨u, ?_⟩
        rw [hu]
        apply SimpleGraph.Reachable.symm
        refine route_reachable_on_interval hloop S (R.route j) 0 i (by simp) ?_
        intro p _ _
        exact hexclude j hj p (fun hp => hcut ⟨p, hp⟩)
  have : Nonempty (Fin n) := hconn.nonempty.map (fun u => (R.retainedVertex u).val)
  refine ⟨fun u v => ?_⟩
  obtain ⟨a, ha⟩ := hattach u
  obtain ⟨b, hb⟩ := hattach v
  exact ha.trans ((retained_vertex_image_reaches R hloop S Q hkeep (hconn a b)).trans hb.symm)

theorem wishpool_solution : wishpool_target_prop := by
  intro n m G H hloop hG _ _ F D hD hFD R P hP
  refine ⟨degree_two_reduction_vertex_count hloop hG hD R, ?_⟩
  intro N hN
  classical
  let M := N.image (firstRouteEdge R) ∪ D
  obtain ⟨hmatch, hdisjoint, hcard⟩ :=
    matching_lift_selection hG hD hFD R hP hN.1 hN.2.1
  have hprotect : ∀ j, mgShortcut R j → j ∈ P := fun j h => (hP j).mpr (Or.inl h)
  refine ⟨M, ⟨hmatch, hdisjoint, ?_, ?_⟩, hcard⟩
  · simpa [M] using lift_connectivity_after_extra_deletion R hloop hG hD hprotect hN ∅ (by simp)
  · intro e _
    simpa [M, Finset.singleton_union] using
      lift_connectivity_after_extra_deletion R hloop hG hD hprotect hN {e} (by simp)
