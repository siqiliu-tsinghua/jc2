module

public import J2.Discriminant.Companion
public import J2.Discriminant.Equations

/-! # Reading the companion equations coefficient by coefficient -/

@[expose] public section
noncomputable section
namespace J2.Discriminant
open Polynomial GD

open Check
variable {K : Type*} [Field K] {A B D R : Polynomial K} {q n m k : ℕ} {σ : ℕ → K}
  {x y : ℕ → Term}

theorem append_value (σ : ℕ → K) (r s : Row) :
    rowValue σ (r++s) = rowValue σ r + rowValue σ s := by
  simp [rowValue]

theorem conv_radial (ha : reads σ x A) (hb : reads σ y B) (p s t : ℤ) (i : ℕ) :
    rowValue σ (conv x y (fun i j => p*i+s*j+t) i) =
      ((p:Polynomial K)*(GD.radial A*B)+(s:Polynomial K)*(A*GD.radial B)+
        (t:Polynomial K)*(A*B)).coeff i := by
  rw [conv_eq ha hb,coeff_add,coeff_add,coeff_intCast_mul,coeff_intCast_mul,
    coeff_intCast_mul,mul_coeff,mul_coeff,mul_coeff]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [radial_coeff,radial_coeff]
  push_cast
  ring

theorem conv_plain (ha : reads σ x A) (hb : reads σ y B) (p : ℤ) (i : ℕ) :
    rowValue σ (conv x y (fun _ _ => p) i) = (p:K)*(A*B).coeff i := by
  rw [conv_eq ha hb,mul_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

def leadSlot (n t i : ℕ) : Term :=
  if n < i then (0,0) else if i = n then (1,1) else (label (i+t),1)

theorem read_lead {t : ℕ} (hm : A.Monic) (hd : A.natDegree = n)
    (h : ∀ i, i < n → value σ (label (i+t)) = A.coeff i) :
    reads σ (leadSlot n t) A := by
  intro i
  rcases lt_trichotomy i n with hi|rfl|hi
  · simp [leadSlot,hi.not_gt,hi.ne,h i hi]
  · simp [leadSlot,value_one,← hd,hm.coeff_natDegree]
  · simp [leadSlot,hi,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]

def companionRows (q : ℕ) : Check.System := fun t i =>
  if t = 0 then
    conv (slot (2*q) 0) (leadSlot q 32) (fun j k => 3*j+(-1:ℤ)*k+(-2)) i ++
      pairRow (slot (3*q) 16 i) (1,1) (2-5*(q:ℤ))
  else
    conv (slot (3*q) 16) (leadSlot q 32) (fun j k => 2*j+(-1:ℤ)*k+(-2)) i ++
      conv (slot (2*q) 0) (slot (2*q) 0) (fun _ _ => 2-5*(q:ℤ)) i

theorem Companion.system (h : Companion q A D R)
    (ha : reads σ (slot (2*q) 0) A) (hd : reads σ (slot (3*q) 16) D)
    (hr : reads σ (leadSlot q 32) R) :
    Solution σ (companionRows q) := by
  intro t i
  unfold companionRows
  split
  · rw [append_value,conv_radial ha hr 3 (-1) (-2),row_pair,hd,value_one,Int.cast_one,mul_one,mul_one,← coeff_intCast_mul]
    have hf := h.first
    unfold theta at hf
    push_cast at hf ⊢
    rw [← coeff_add]
    conv_rhs => rw [← coeff_zero (R := K) i]
    apply congrArg (fun P : Polynomial K => P.coeff i)
    linear_combination hf
  · rw [append_value,conv_radial hd hr 2 (-1) (-2),conv_plain ha ha,← coeff_intCast_mul,
      ← coeff_add]
    have hf := h.second
    unfold theta at hf
    push_cast at hf ⊢
    conv_rhs => rw [← coeff_zero (R := K) i]
    apply congrArg (fun P : Polynomial K => P.coeff i)
    linear_combination hf

/-- A row of sixteen slots per polynomial, indexed by exponent. -/
def cells (V : ℕ → Polynomial K) (x : ℕ) := (V (decode x / 16)).coeff (decode x % 16)

theorem cells_read (V : ℕ → Polynomial K) {i t : ℕ} (ht : t < 96) (hi : i < 16) :
    value (cells V) (label (i+16*t)) = (V t).coeff i := by
  let v := fun j => (V (j / 16)).coeff (j % 16)
  have hh := value_wide v (i := i+16*t) (by omega)
  rw [show v (i+16*t) = (V t).coeff i by
    simp only [v,show (i+16*t)/16 = t by omega,show (i+16*t)%16 = i by omega]] at hh
  exact hh

theorem Companion.tables {V : ℕ → Polynomial K} (h : Companion q (V 0) (V 1) (V 2))
    (hq : q ≤ 5) (ha : (V 0).Monic) (hd : (V 1).Monic) (da : (V 0).natDegree = 2*q)
    (dd : (V 1).natDegree = 3*q) (za : (V 0).coeff 0 = 0) (zd : (V 1).coeff 0 = 0) :
    Solution (cells V) (companionRows q) :=
  h.system (read_slot ha da za (fun i _ hi => cells_read V (t := 0) (by decide) (by omega)))
    (read_slot hd dd zd (fun i _ hi => cells_read V (t := 1) (by decide) (by omega)))
    (read_lead h.monic h.degree (fun i hi => cells_read V (t := 2) (by decide) (by omega)))

end J2.Discriminant
