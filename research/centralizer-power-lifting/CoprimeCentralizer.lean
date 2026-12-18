import Target
import Mathlib.Tactic.Group

open scoped BigOperators

namespace ChernikovCentralizer

theorem map_centralizer_singleton_of_power_bijective
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (onto : Function.Surjective f)
    (abelian : ∀ u v : f.ker, u * v = v * u) {x : G} {n : ℕ} (hx : x ^ n = 1)
    (bij : Function.Bijective (fun u : f.ker => u ^ n)) :
    (Subgroup.centralizer ({x} : Set G)).map f =
      Subgroup.centralizer ({f x} : Set Q) := by
  classical
  let : CommGroup f.ker := { (inferInstance : Group f.ker) with mul_comm := abelian }
  ext q
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩ _ rfl
    have eq := Subgroup.mem_centralizer_iff.mp hg x (Set.mem_singleton x)
    simpa only [map_mul] using congrArg f eq
  · intro hq
    obtain ⟨g, rfl⟩ := onto q
    have cx : Commute (f g) (f x) := (hq (f x) (Set.mem_singleton (f x))).symm
    let y := g * x * g⁻¹
    have qy : f y = f x := by simpa only [y, map_mul, map_inv] using cx.mul_inv_cancel
    have hy : y ^ n = 1 := by
      change (MulAut.conj g x) ^ n = 1
      rw [← map_pow, hx, map_one]
    let a (i : ℕ) : f.ker := ⟨y^i * (x^i)⁻¹, by simp [qy]⟩
    let d := a 1
    let T : f.ker →* f.ker :=
      { toFun := fun u => ⟨x*u.val*x⁻¹, by simp [show f u.val = 1 from u.property]⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun _ _ => Subtype.ext (by simp [mul_assoc]) }
    have recur (i : ℕ) : a (i+1) = d * T (a i) := by
      apply Subtype.ext
      change y^(i+1)*(x^(i+1))⁻¹ = (y^1*(x^1)⁻¹) * (x*(y^i*(x^i)⁻¹)*x⁻¹)
      rw [pow_succ' y, pow_succ x]
      simp only [pow_one]
      group
    have ends : a n = a 0 := by
      apply Subtype.ext
      change y^n * (x^n)⁻¹ = y^0 * (x^0)⁻¹
      simp [hx, hy]
    let A := ∏ i ∈ Finset.range n, a i
    have rotate : (∏ i ∈ Finset.range n, a (i+1)) = A := by
      have h1 := Finset.prod_range_succ a n
      have h2 := Finset.prod_range_succ' a n
      rw [h1, ← ends] at h2
      exact mul_right_cancel h2.symm
    have Aeq : A = d^n * T A := calc
      A = ∏ i ∈ Finset.range n, a (i+1) := rotate.symm
      _ = d^n * T A := by
        simp only [recur, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range, A, map_prod]
    obtain ⟨b, hb⟩ := bij.2 A
    have dEq : b / T b = d := by
      apply bij.1
      change b^n = A at hb
      change (b / T b)^n = d^n
      rw [div_pow, hb, ← map_pow, hb]
      calc
        A / T A = (d^n * T A) / T A := congrArg (fun v => v / T A) Aeq
        _ = d^n := by simp [div_eq_mul_inv, mul_assoc]
    let lift := b.val⁻¹ * g
    refine ⟨lift, ?_, ?_⟩
    · apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      have eq := congrArg (fun u : f.ker => u.val) dEq
      change b.val / (x*b.val*x⁻¹) = y^1*(x^1)⁻¹ at eq
      simp only [div_eq_mul_inv, pow_one] at eq
      have yEq : y = b.val * x * b.val⁻¹ := by
        calc
          y = (y*x⁻¹)*x := by group
          _ = b.val*x*b.val⁻¹ := by rw [← eq]; group
      have conjEq : lift * x * lift⁻¹ = x := by
        change (b.val⁻¹*g) * x * (b.val⁻¹*g)⁻¹ = x
        calc
          _ = b.val⁻¹*y*b.val := by dsimp [y]; group
          _ = x := by rw [yEq]; group
      exact (mul_inv_eq_iff_eq_mul.mp conjEq).symm
    · simp [lift, show f b.val = 1 from b.property]

#print axioms map_centralizer_singleton_of_power_bijective

theorem virtually_solvable_of_abelian_kernel
    {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (abelian : ∀ u v : f.ker, u * v = v * u)
    (quotientResult : ∃ S : Subgroup Q, S.FiniteIndex ∧ Group.IsSolvable S) :
    ∃ P : Subgroup G, P.FiniteIndex ∧ Group.IsSolvable P := by
  obtain ⟨S, index, solvable⟩ := quotientResult
  let P := S.comap f
  refine ⟨P, inferInstance, ?_⟩
  let g : P →* S :=
    { toFun := fun x => ⟨f x.val, x.property⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x.val y.val) }
  let i : g.ker →* f.ker :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have : Group.IsSolvable g.ker := Group.isSolvable_of_comm (fun u v =>
    Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) (abelian (i u) (i v)))))
  exact Group.isSolvable_of_ker_le_range g.ker.subtype g
    (by rw [Subgroup.range_subtype])

#print axioms virtually_solvable_of_abelian_kernel

end ChernikovCentralizer
