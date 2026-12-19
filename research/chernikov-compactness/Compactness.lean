import Target
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.SetTheory.Cardinal.Finite

open Filter
open scoped commutatorElement

namespace ChernikovCompactness

variable {G : Type*} [Group G]

private def limitSubgroup (f : Filter (Finset G)) (R : Finset G → Subgroup G) : Subgroup G where
  carrier := {x | ∀ᶠ s in f, x ∈ R s}
  one_mem' := Filter.Eventually.of_forall fun s => (R s).one_mem
  mul_mem' := fun hx hy => (hx.and hy).mono fun s hs => (R s).mul_mem hs.1 hs.2
  inv_mem' := fun hx => hx.mono fun s hs => (R s).inv_mem hs

private def series (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | d + 1 => ⁅series H d, series H d⁆

private theorem series_map (H : Subgroup G) (d : ℕ) :
    (derivedSeries H d).map H.subtype = series H d := by
  induction d with
  | zero =>
    change Subgroup.map H.subtype ⊤ = H
    ext x
    simp [Subgroup.mem_map]
  | succ d ih => simp only [derivedSeries_succ, Subgroup.map_commutator, ih, series]

private theorem series_limit (f : Filter (Finset G)) (R : Finset G → Subgroup G)
    (d : ℕ) :
    series (limitSubgroup f R) d ≤ limitSubgroup f (fun s => series (R s) d) := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact (ih hx |>.and (ih hy)).mono fun s h =>
      Subgroup.commutator_mem_commutator h.1 h.2

private theorem series_trivial_iff (H : Subgroup G) (d : ℕ) :
    series H d = ⊥ ↔ derivedSeries H d = ⊥ := by
  rw [← series_map]
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro x hx
    have hmem : (x : G) ∈ (derivedSeries H d).map H.subtype :=
      Subgroup.mem_map_of_mem _ hx
    rw [h, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  · intro h
    rw [h, Subgroup.map_bot]

private theorem index_bound (U : Ultrafilter (Finset G))
    (atTop_le : (U : Filter (Finset G)) ≤ Filter.atTop) (L R : Finset G → Subgroup G)
    (contains : ∀ s g, g ∈ s → g ∈ L s) (finiteL : ∀ s, Finite (L s))
    {B : ℕ} (upper : ∀ s, (R s).relIndex (L s) ≤ B) :
    ∀ _ : Fin (B+1) ↪ G ⧸ limitSubgroup U R, False := by
  intro e
  let H := limitSubgroup U R
  let g : Fin (B+1) → G := fun i => (e i).out
  have reps : ∀ i, (g i : G ⧸ H) = e i := fun i => Quotient.out_eq (e i)
  have separated i j (hne : i ≠ j) : (g i)⁻¹ * g j ∉ H := by
    intro hmem
    apply hne
    apply e.injective
    rw [← reps i, ← reps j]
    exact QuotientGroup.eq.mpr hmem
  have inL : ∀ᶠ s in (U : Filter (Finset G)), ∀ i, g i ∈ L s :=
    Filter.eventually_all.mpr fun i => by
      have hmem : ∀ᶠ s in (U : Filter (Finset G)), g i ∈ s :=
        (Filter.eventually_finset_mem_atTop (g i)).filter_mono atTop_le
      exact hmem.mono fun s hs => contains s _ hs
  have apart : ∀ᶠ s in (U : Filter (Finset G)), ∀ i j, i ≠ j → (g i)⁻¹ * g j ∉ R s := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall fun _ hne => (hne h).elim
    · have hv : ¬ ∀ᶠ s in (U : Filter (Finset G)), (g i)⁻¹ * g j ∈ R s := separated i j h
      exact (Ultrafilter.eventually_not.mpr hv).mono fun _ hs _ => hs
  obtain ⟨s, hL, hR⟩ := (inL.and apart).exists
  let K := L s
  let J := (R s).subgroupOf K
  let v : Fin (B+1) → K ⧸ J := fun i => ↑(⟨g i, hL i⟩ : K)
  have inj : Function.Injective v := by
    intro i j hv
    by_contra hij
    have membership : (⟨g i, hL i⟩ : K)⁻¹ * ⟨g j, hL j⟩ ∈ J :=
      QuotientGroup.eq.mp hv
    exact hR i j hij membership
  have : Finite K := finiteL s
  have : Finite (K ⧸ J) := Finite.of_surjective _ QuotientGroup.mk_surjective
  have bound := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin] at bound
  have lower : B + 1 ≤ (R s).relIndex (L s) := bound
  exact (Nat.not_succ_le_self B) (lower.trans (upper s))

theorem virtually_solvable_of_uniform_local_bounds
    (L R : Finset G → Subgroup G) (contains : ∀ s g, g ∈ s → g ∈ L s)
    (finiteL : ∀ s, Finite (L s)) (B d : ℕ)
    (upper : ∀ s, (R s).relIndex (L s) ≤ B)
    (soluble : ∀ s, derivedSeries (R s) d = ⊥) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ B ∧ derivedSeries H d = ⊥ := by
  classical
  obtain ⟨U, hU⟩ := exists_ultrafilter_le (Filter.atTop : Filter (Finset G))
  let H := limitSubgroup U R
  have noemb := index_bound U hU L R contains finiteL upper
  have hfinite : Finite (G ⧸ H) := by
    by_contra h
    have : Infinite (G ⧸ H) := not_finite_iff_infinite.mp h
    exact noemb ((Fin.valEmbedding : Fin (B+1) ↪ ℕ).trans (Infinite.natEmbedding _))
  have hindex : H.FiniteIndex := H.finiteIndex_iff_finite_quotient.mpr hfinite
  have upperIndex : H.index ≤ B := by
    let _ := Fintype.ofFinite (G ⧸ H)
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    by_contra! h
    let e : Fin (B+1) ↪ G ⧸ H :=
      (Fin.castLEEmb h).trans (Fintype.equivFin (G ⧸ H)).symm.toEmbedding
    exact noemb e
  refine ⟨H, hindex, upperIndex, (series_trivial_iff H d).1 ?_⟩
  apply le_antisymm _ bot_le
  intro x hx
  have member := series_limit (U : Filter (Finset G)) R d hx
  change ∀ᶠ s in (U : Filter (Finset G)), x ∈ series (R s) d at member
  obtain ⟨s, hs⟩ := member.exists
  rw [(series_trivial_iff (R s) d).2 (soluble s)] at hs
  exact hs

theorem chernikov_conclusion_of_uniform_bounds
    (locallyFinite : ∀ S : Set G, S.Finite → Finite (Subgroup.closure S))
    (x : G) (B d : ℕ)
    (bound : ∀ L : Subgroup G, Finite L → x ∈ L →
      ∃ J : Subgroup L, J.index ≤ B ∧ derivedSeries J d = ⊥) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ H.index ≤ B ∧ Group.IsSolvable H := by
  let L : Finset G → Subgroup G := fun s => Subgroup.closure (insert x (↑s : Set G))
  have hfinite s : Finite (L s) := locallyFinite _ (s.finite_toSet.insert x)
  have hx s : x ∈ L s := Subgroup.subset_closure (Set.mem_insert _ _)
  choose J hindex hderived using fun s => bound (L s) (hfinite s) (hx s)
  let R : Finset G → Subgroup G := fun s => (J s).map (L s).subtype
  have relative s : (R s).relIndex (L s) ≤ B := by
    change ((R s).comap (L s).subtype).index ≤ B
    rw [Subgroup.comap_map_eq_self_of_injective (L s).subtype_injective]
    exact hindex s
  have derived s : derivedSeries (R s) d = ⊥ := by
    let e : J s ≃* R s := (J s).equivMapOfInjective (L s).subtype (L s).subtype_injective
    rw [← map_derivedSeries_eq (f := e.toMonoidHom) e.surjective, hderived s, Subgroup.map_bot]
  obtain ⟨H, hH, hi, hd⟩ := virtually_solvable_of_uniform_local_bounds L R
    (fun s g hg => Subgroup.subset_closure (Set.mem_insert_of_mem _ hg))
    hfinite B d relative derived
  exact ⟨H, hH, hi, ⟨d, hd⟩⟩

end ChernikovCompactness

#print axioms ChernikovCompactness.virtually_solvable_of_uniform_local_bounds

#print axioms ChernikovCompactness.chernikov_conclusion_of_uniform_bounds
