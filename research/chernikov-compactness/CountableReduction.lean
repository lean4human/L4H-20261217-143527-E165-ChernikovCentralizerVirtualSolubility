import Compactness
import Mathlib.Data.Set.Countable

open Set Subgroup

namespace ChernikovCompactness

universe u

private theorem chernikov_countable {C : Type*} [Group C] (h : chernikovGroup C) :
    Countable C := by
  obtain ⟨D, _, finiteIndex, n, P, p, factors, ⟨e⟩⟩ := h
  let : ∀ i, Countable (P i) := fun i => by
    obtain ⟨_, a, _, _, covers⟩ := factors i
    let power (k : ℕ × ℕ) := a k.1 ^ k.2
    have onto : Function.Surjective power := by
      intro x
      obtain ⟨i, k, hk⟩ := covers x
      exact ⟨(i, k), hk.symm⟩
    exact onto.countable
  let : Countable D := e.injective.countable
  let : Finite (C ⧸ D) := D.finiteIndex_iff_finite_quotient.mp finiteIndex
  exact (groupEquivQuotientProdSubgroup (s := D)).injective.countable

private theorem countable_closure_of_locally_finite {G : Type*} [Group G]
    (lf : ∀ S : Set G, S.Finite → Finite (closure S)) {S : Set G} (cs : S.Countable) :
    Countable (closure S) := by
  let : Countable S := cs
  let L (s : Finset S) : Subgroup G := closure (Subtype.val '' (s : Set S))
  have mono : Monotone L := fun s t h => closure_mono (image_mono h)
  have eq : closure S = ⨆ s, L s := by
    apply le_antisymm
    · apply (closure_le _).mpr
      intro x hx
      exact le_iSup L ({⟨x, hx⟩} : Finset S) (subset_closure ⟨⟨x, hx⟩, by simp, rfl⟩)
    · apply iSup_le
      intro s
      apply (closure_le _).mpr
      rintro _ ⟨x, _, rfl⟩
      exact subset_closure x.property
  change ((closure S : Subgroup G) : Set G).Countable
  rw [eq, coe_iSup_of_directed mono.directed_le]
  apply countable_iUnion
  intro s
  let : Finite (L s) := lf _ (s.finite_toSet.image _)
  exact (Set.toFinite (L s : Set G)).countable

private theorem subgroup_locally_finite {G : Type*} [Group G]
    (lf : ∀ S : Set G, S.Finite → Finite (closure S)) (H : Subgroup G) :
    ∀ S : Set H, S.Finite → Finite (closure S) := by
  intro S hs
  have eq : (closure S).map H.subtype = closure (H.subtype '' S) :=
    MonoidHom.map_closure H.subtype S
  let : Finite ((closure S).map H.subtype) := eq ▸ lf _ (hs.image H.subtype)
  let e := (closure S).equivMapOfInjective H.subtype H.subtype_injective
  exact Finite.of_injective e e.injective

private theorem bounds_restrict {G K : Type*} [Group G] [Group K]
    (f : K →* G) (hf : Function.Injective f) (H : Subgroup G) [H.FiniteIndex]
    (d : ℕ) (derived : derivedSeries H d = ⊥) :
    (H.comap f).index ≤ H.index ∧ derivedSeries (H.comap f) d = ⊥ := by
  constructor
  · rw [index_comap, ← relIndex_top_right]
    exact relIndex_le_of_le_right le_top (by simpa using FiniteIndex.index_ne_zero (H := H))
  · let g : H.comap f →* H := (f.comp (H.comap f).subtype).codRestrict H fun a => a.property
    have inj : Function.Injective g := fun a b h =>
      Subtype.ext (hf (congrArg (fun y : H => (y : G)) h))
    have image := map_derivedSeries_le_derivedSeries g d
    rw [derived, map_le_iff_le_comap, MonoidHom.comap_bot, (MonoidHom.ker_eq_bot_iff g).mpr inj]
      at image
    exact le_antisymm image bot_le

private def centralizerEquiv {G : Type*} [Group G] {x : G} (H : Subgroup G)
    (contains : Subgroup.centralizer ({x} : Set G) ≤ H) (hx : x ∈ H) :
    Subgroup.centralizer ({(⟨x, hx⟩ : H)} : Set H) ≃* Subgroup.centralizer ({x} : Set G) where
  toFun y := ⟨y.val.val, mem_centralizer_singleton_iff.mpr (congrArg (fun g : H => (g : G))
      (mem_centralizer_singleton_iff.mp y.property))⟩
  invFun y := ⟨⟨y.val, contains y.property⟩,
    mem_centralizer_singleton_iff.mpr (Subtype.ext (mem_centralizer_singleton_iff.mp y.property))⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- A counterexample to the marked centralizer question can be restricted to a countable
locally finite subgroup containing the whole centralizer, without becoming virtually solvable. -/
theorem countable_witness_with_same_centralizer {G : Type*} [Group G]
    (lf : ∀ S : Set G, S.Finite → Finite (closure S)) (x : G)
    (hc : chernikovGroup (Subgroup.centralizer ({x} : Set G)))
    (fails : ¬ ∃ J : Subgroup G, J.FiniteIndex ∧ Group.IsSolvable J) :
    ∃ (H : Subgroup G) (hx : x ∈ H), Countable H ∧
      (∀ S : Set H, S.Finite → Finite (closure S)) ∧
      Nonempty (Subgroup.centralizer ({(⟨x, hx⟩ : H)} : Set H) ≃* Subgroup.centralizer ({x} : Set G)) ∧
      ¬ ∃ J : Subgroup H, J.FiniteIndex ∧ Group.IsSolvable J := by
  classical
  have obstruction (b d : ℕ) : ∃ L : Subgroup G, Finite L ∧ x ∈ L ∧
      ¬ ∃ J : Subgroup L, J.index ≤ b ∧ derivedSeries J d = ⊥ := by
    by_contra! h
    obtain ⟨J, hi, _, hs⟩ := chernikov_conclusion_of_uniform_bounds lf x b d h
    exact fails ⟨J, hi, hs⟩
  choose L finiteL _ bad using fun bd : ℕ × ℕ => obstruction bd.1 bd.2
  let C := Subgroup.centralizer ({x} : Set G)
  let S : Set G := (C : Set G) ∪ ⋃ bd, (L bd : Set G)
  let H := closure S
  have contains : C ≤ H := fun _ z => subset_closure (Or.inl z)
  have hx : x ∈ H := contains (mem_centralizer_singleton_iff.mpr rfl)
  have countableS : S.Countable := by
    have cC : (C : Set G).Countable := chernikov_countable hc
    apply cC.union
    exact countable_iUnion fun bd => by
      let := finiteL bd
      exact (Set.toFinite (L bd : Set G)).countable
  refine ⟨H, hx, countable_closure_of_locally_finite lf countableS,
    subgroup_locally_finite lf H, ⟨centralizerEquiv H contains hx⟩, ?_⟩
  rintro ⟨J, hi, ⟨d, derived⟩⟩
  let bd := (J.index, d)
  have includeL : L bd ≤ H := fun g hg => subset_closure (Or.inr (mem_iUnion.mpr ⟨bd, hg⟩))
  let f := Subgroup.inclusion includeL
  exact bad bd ⟨J.comap f, bounds_restrict f (Subgroup.inclusion_injective includeL) J d derived⟩


private theorem quasicyclic_of_equiv {A B : Type*} [Group A] [Group B]
    {p : ℕ} (e : A ≃* B) (h : quasicyclicAt p A) : quasicyclicAt p B := by
  obtain ⟨prime, a, orders, steps, covers⟩ := h
  refine ⟨prime, e ∘ a, ?_, ?_, ?_⟩
  · exact fun i => (e.orderOf_eq (a i)).trans (orders i)
  · intro i
    exact (map_pow e (a (i + 1)) p).symm.trans (congrArg e (steps i))
  · intro y
    obtain ⟨i, k, hk⟩ := covers (e.symm y)
    refine ⟨i, k, ?_⟩
    calc
      y = e (e.symm y) := (e.apply_symm_apply y).symm
      _ = e (a i ^ k) := congrArg e hk
      _ = (e (a i)) ^ k := map_pow e _ _

private theorem chernikov_of_equiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (h : chernikovGroup A) : chernikovGroup B := by
  obtain ⟨D, normal, finiteIndex, n, P, p, factors, ⟨product⟩⟩ := h
  let D' := D.map e.toMonoidHom
  let onD : D ≃* D' := e.subgroupMap D
  let P' (i : Fin n) := (P i).map onD.toMonoidHom
  refine ⟨D', normal.map _ e.surjective, ?_, n, P', p, ?_, ?_⟩
  · exact ⟨(D.index_map_equiv e).symm ▸ finiteIndex.index_ne_zero⟩
  · exact fun i => quasicyclic_of_equiv (onD.subgroupMap (P i)) (factors i)
  · exact ⟨onD.symm.trans (product.trans (MulEquiv.piCongrRight
      fun i => onD.subgroupMap (P i)))⟩

/-- Restricting the frozen centralizer question to countable groups gives an equivalent claim. -/
theorem wishpool_target_iff_countable : wishpool_target_prop.{u} ↔
    ∀ (G : Type u) [Group G] [Countable G],
      (∀ S : Set G, S.Finite → Finite (closure S)) →
      (∃ x : G, chernikovGroup (Subgroup.centralizer ({x} : Set G))) →
      ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H := by
  constructor
  · intro all G _ _ lf someCentralizer
    exact all G lf someCentralizer
  · intro countable G _ lf
    rintro ⟨x, hc⟩
    by_contra fails
    obtain ⟨H, hx, hCount, hLf, ⟨e⟩, notVirtuallySolvable⟩ :=
      countable_witness_with_same_centralizer lf x hc fails
    let : Countable H := hCount
    exact notVirtuallySolvable (countable H hLf ⟨⟨x, hx⟩, chernikov_of_equiv e.symm hc⟩)

end ChernikovCompactness

#print axioms ChernikovCompactness.countable_witness_with_same_centralizer
#print axioms ChernikovCompactness.wishpool_target_iff_countable
