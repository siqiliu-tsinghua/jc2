module

public import J2.Fourteen392.Move
public import J2.Orbit360.CenterRows
public import J2.FivePairs.Angular
public import J2.Approx.DoubleTerm

/-! # The central amplitude and its scale-free quartic -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

open ClockReduction Orbit360
variable {u s : Finset K}

open GD

omit [IsAlgClosed K] [CharZero K] in
theorem central_entry (hp : Bound (inward 1 3) P (-↑n)) (hs : a ≠ 0)
    (hl : (initialCol P 1 3 n).leadingCoeff = a) (he : 3*i+j = n) :
    entry (ang 1 3 n P) 0 i = a*(unitLeading (initialCol P 1 3 n)).coeff j := by
  rw [ang_read (a := 1) (b := 3) hp (by decide) (j := j) (by omega),
    unitLeading,coeff_mul_C,hl,Bound.initial_entry (a := 1) (b := 3)
      (k := n) (i := i) (by simpa using hp) (by decide) (by omega)]
  field_simp

omit [IsAlgClosed K] in
theorem read_ratio (hs : a ≠ 0) (ht : TwoHundred.Angle A B) (h : Ratio P Q U 0 3)
    (hp : ∀ i j, 3*i+j = 12 → entry P 0 i = a^3*A.coeff j)
    (hq : ∀ i j, 3*i+j = 16 → entry Q 0 i = a^4*B.coeff j) :
    entry U 0 3 = a*(A.coeff 3-2*(A.coeff 9/3)*(A.coeff 6-3*(A.coeff 9/3)^2)-
      (A.coeff 9/3)^3)/3 := by
  have h₀ := h 0 le_rfl 0 (by decide)
  have h₁ := h 0 le_rfl 1 (by decide)
  have h₂ := h 0 le_rfl 2 (by decide)
  have h₃ := h 0 le_rfl 3 (by decide)
  simp only [entry_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.reduceSub,
    hp 0 12 rfl,hp 1 9 rfl,hp 2 6 rfl,hp 3 3 rfl,hq 0 16 rfl,hq 1 13 rfl,hq 2 10 rfl,
    hq 3 7 rfl,ht.topA,ht.topB,mul_one] at h₀ h₁ h₂ h₃
  obtain ⟨p,e,b,_,_,ha,hb,hc,hu,hv,hw⟩ := ht.scalars.read
  rw [ha,hb,hc]
  rw [ha,hu] at h₁
  rw [ha,hb,hv] at h₂
  rw [ha,hb,hc,hw] at h₃
  apply mul_left_cancel₀ (pow_ne_zero 3 hs)
  linear_combination h₃ - 3*p*h₂ + (6*p^2-e)*h₁ + (-10*p^3+5*p*e-b)*h₀


omit [IsAlgClosed K] [CharZero K] in
theorem EightSites.leading (ho : EightSites f u) {r : ℕ} (hp : border P = f^r) :
    (border P).coeff (r*4) = ((sites u id).eval 0)^r := by
  have he : f = (X-C (0:K))^4*sites u id := by rw [map_zero,sub_zero,← ho.factor]
  have hh := centered_top hp he
  simpa [center] using hh

theorem Twelve.central (h : Twelve P Q f J) (hm : Mixed f) (ho : EightSites f u)
    (hv : Value P (y K^4*Q) 12 160 3 v) :
    FivePairs.Quartic (24*v^3*((sites u id).eval 0)^4/J) := by
  have c := h.chart hm.1 (by decide)
  simp only [center,map_zero,add_zero,subst_id] at c
  have t := TwoHundred.central_tie c
  let A := initialCol P 1 3 12
  let B := initialCol Q 1 3 16
  let l := (sites u id).eval 0
  have hn : l ≠ 0 := ho.unit
  have h₁ : A.leadingCoeff = l^3 := by
    have hd : A.natDegree = 12 := c.first.column_degree t.ap t.bp t.first
    rw [← coeff_natDegree,hd]
    exact (t.first.initial_top t.bp).trans (ho.leading h.first)
  have h₂ : B.leadingCoeff = l^4 := by
    have hd : B.natDegree = 16 := c.second.column_degree t.ap t.bp t.second
    rw [← coeff_natDegree,hd]
    exact (t.second.initial_top t.bp).trans (ho.leading h.second)
  have ht := TwoHundred.angle c t
  have hw : Value (P^1) (test 0 0 ^ 4*Q^1) (1*12) 160 3 v := by
    simpa [Orbit360.test] using hv
  obtain ⟨U,hu,he⟩ := central_ratio (n := 16) (r := 0) hw (by decide)
    t.first t.second (by decide) (by decide) (by decide)
  rw [pow_one,pow_one] at hu
  have hr := read_ratio hn ht hu
    (fun _ _ => central_entry t.first (pow_ne_zero 3 hn) h₁)
    (fun _ _ => central_entry t.second (pow_ne_zero 4 hn) h₂)
  rw [he] at hr
  have hj : J = 2*((unitLeading A).coeff 0*(unitLeading B).coeff 1)*l^7 := by
    have h₃ : B.coeff 0 = 0 := t.second.initial_gap t.coprime (by decide) (by decide)
    have hb : 3*A*derivative B-4*derivative A*B = C ((3:K)*J/2) := by
      simpa using t.end_eqn (D := 2) (d := 2) h.equation (by decide) (by decide) (by decide)
    have he := congrArg (fun f : K[X] => f.coeff 0) hb
    simp [coeff_derivative,h₃] at he
    rw [unitLeading,unitLeading,coeff_mul_C,coeff_mul_C,h₁,h₂]
    field_simp
    linear_combination -2*he/3
  have hl : (unitLeading A).coeff 0*(unitLeading B).coeff 1 ≠ 0 := ht.scalars.last
  convert FivePairs.quartic ht.scalars using 1
  rw [hj,hr]
  change 24*(l*_/3)^3*l^4/(2*((unitLeading A).coeff 0*(unitLeading B).coeff 1)*l^7) = _
  have h₄ := left_ne_zero_of_mul hl
  have h₅ := right_ne_zero_of_mul hl
  dsimp [A,B] at *
  field_simp
  ring

end J2.Fourteen392
