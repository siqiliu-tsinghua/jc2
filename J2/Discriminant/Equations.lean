module

public import J2.Discriminant.Necessary
public import J2.Check.Weighted
public import J2.Check.Labels

/-! # Reading the high coefficients of the differential identities -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Discriminant
open GD

variable {K : Type*} [Field K] {A B T N p q W Z D H F I : Polynomial K}
  {J s u L c : K} {m k n : ℕ}

open Check

variable {x y : ℕ → Term} {σ : ℕ → K} {a b j : K}

def reads (σ : ℕ → K) (x : ℕ → Term) (A : Polynomial K) :=
  ∀ i : ℕ, ((x i).2:K)*value σ (x i).1 = A.coeff i

def conv (x y : ℕ → Term) (r : ℕ → ℕ → ℤ) (k : ℕ) : Row :=
  (List.range (k+1)).flatMap fun i => pairRow (x i) (y (k-i)) (r i (k-i))

theorem conv_eq (h : reads σ x A) (g : reads σ y B) (r : ℕ → ℕ → ℤ) (k : ℕ) :
    rowValue σ (conv x y r k) =
      ∑ i ∈ Finset.range (k+1), (r i (k-i):K)*A.coeff i*B.coeff (k-i) := by
  simp only [conv,row_range,row_pair,reads] at *
  simp only [h,g]

theorem mul_coeff (A B : Polynomial K) (k : ℕ) :
    (A*B).coeff k = ∑ i ∈ Finset.range (k+1), A.coeff i*B.coeff (k-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => A.coeff i*B.coeff j)]

def curv (i j : ℕ) : ℤ := 2*((j:ℤ)*j-j)-i*j

theorem hess_coeff (h : reads σ x A) (k : ℕ) :
    rowValue σ (conv x x curv k) = (hessian A).coeff k := by
  rw [conv_eq h h,hessian,sq,mul_assoc,coeff_sub,coeff_ofNat_mul,mul_coeff,mul_coeff,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [curv,coeff_sub,radial_coeff]
  push_cast
  ring

theorem zero_coeff (h : reads σ x A) (k : ℕ) :
    rowValue σ (conv x x (fun i j => 12-6*(j:ℤ)+3*curv i j) k) =
      (12*(A*A)-6*(A*GD.radial A)+3*hessian A).coeff k := by
  rw [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul,
    ← hess_coeff h,conv_eq h h,conv_eq h h,mul_coeff,mul_coeff]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [radial_coeff]
  push_cast
  ring

theorem lin_coeff (h : reads σ x A) (k : ℕ) (p q : ℤ) :
    rowValue σ (conv x x (fun _ j => p+q*j) k) =
      ((p:K)*(A*A).coeff k+(q:K)*(A*GD.radial A).coeff k) := by
  rw [conv_eq h h,mul_coeff,mul_coeff,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [radial_coeff]
  push_cast
  ring

theorem mul_curv (h : reads σ x A) (k : ℕ) (p : ℤ) :
    rowValue σ (conv x x (fun i j => p*curv i j) k) = (p:K)*(hessian A).coeff k := by
  rw [← hess_coeff h,conv_eq h h,conv_eq h h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

def lhs (x : ℕ → Term) (i : ℕ) : Weighted := [
  (1,conv x x (fun i j => 12-6*(j:ℤ)+3*curv i j) i),
  (label 3,conv x x (fun _ j => -4+3*(j:ℤ)) i),
  (label 1,conv x x (fun _ j => -2+0*(j:ℤ)) (i+1)),
  (label 0,conv x x (fun _ j => 0+3*(j:ℤ)) (i+1)),
  (label 2,conv x x (fun i j => 6*curv i j) (i+1)),
  (label 2*label 2,conv x x (fun i j => 3*curv i j) (i+2))]

theorem lhs_eq (h : reads σ x A) (ha : value σ (label 0) = a) (hb : value σ (label 1) = b)
    (hu : value σ (label 2) = u) (hj : value σ (label 3) = j) (i : ℕ) :
    weightedValue σ (lhs x i) = (condition A j a b u).coeff (i+2) := by
  simp only [lhs,weightedValue,value_one,value_mul,ha,hb,hu,hj,zero_coeff h,
    lin_coeff h,mul_curv h]
  conv_rhs => rw [condition,coeff_add,coeff_add,coeff_mul_X_pow,coeff_mul_X,← map_pow,coeff_C_mul]
  simp only [coeff_add,coeff_sub,coeff_C_mul,neg_mul,coeff_neg,coeff_ofNat_mul]
  push_cast
  ring

def angular (x y : ℕ → Term) (i : ℕ) : Weighted :=
  [(1,conv x y (fun i j => 3*(i:ℤ)-2*j) i)]

theorem angular_eq (h : reads σ x A) (g : reads σ y B) (i : ℕ) :
    weightedValue σ (angular x y i) = (theta 3 2 A B).coeff i := by
  rw [angular,weightedValue,weightedValue,value_one,one_mul,add_zero,conv_eq h g,theta_coeff,
    mul_coeff,mul_coeff,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [radial_coeff,radial_coeff]
  push_cast
  ring

def slot (m t i : ℕ) : Term :=
  if i = 0 ∨ m < i then (0,0) else if i = m then (1,1) else (label (i+t),1)

theorem read_slot {t : ℕ} (hm : A.Monic) (hd : A.natDegree = m) (hz : A.coeff 0 = 0)
    (h : ∀ i : ℕ, 0 < i → i < m → value σ (label (i+t)) = A.coeff i) :
    reads σ (slot m t) A := by
  intro i
  by_cases hi : i = 0
  · simp [slot,hi,hz]
  rcases lt_trichotomy i m with hl|rfl|hl
  · simp [slot,hi,hl.not_gt,hl.ne,h i (by omega) hl]
  · simp [slot,(show A.natDegree ≠ 0 by omega),value_one,← hd,hm.coeff_natDegree]
  · simp [slot,hl,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hl)]

def smallRow (m i : ℕ) := lhs (slot m 3) i

def angleRow (m n i : ℕ) := angular (slot m 3) (slot n (3+m)) i

structure System (m n : ℕ) (σ : ℕ → K) : Prop where
  nz : value σ (label 4) ≠ 0
  first : ∀ i, m < i → weightedValue σ (smallRow m i) = 0
  second : ∀ i, 2 < i → weightedValue σ (angleRow m n i) = 0

theorem Model.system (h : Model m n A B j a b u) (hm : 1 < m) (hn : m+n+3 ≤ 1536) :
    ∃ σ : ℕ → K, System m n σ := by
  let v : ℕ → K := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then u
    else if i = 3 then j else if i ≤ 3+m then A.coeff (i-3) else B.coeff (i-(3+m))
  let σ := fun x => v (decode x)
  have hv (i : ℕ) (hi : i < 1536) : value σ (label i) = v i := value_wide v hi
  have ha := read_slot (t := 3) h.ma h.da h.za (σ := σ) (by
    intro i hi hl
    rw [hv _ (by omega)]
    simp [v,show i+3 ≠ 1 by omega,show i+3 ≠ 2 by omega,hi.ne',show i+3 ≤ 3+m by omega])
  have hb := read_slot (t := 3+m) h.mb h.db h.zb (σ := σ) (by
    intro i hi hl
    rw [hv _ (by omega)]
    simp [v,show i+(3+m) ≠ 1 by omega,show i+(3+m) ≠ 2 by omega,
      show i+(3+m) ≠ 3 by omega,hi.ne',
      show ¬ i+(3+m) ≤ 3+m by omega])
  have hz := ha 1
  simp [slot,hm.ne,hm.not_gt] at hz
  refine ⟨σ,hz.trans_ne h.nz,?_,?_⟩
  · intro i hi
    rw [smallRow,lhs_eq ha (a := a) (b := b) (u := u) (j := j)
      (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide)) (hv _ (by decide))]
    exact coeff_eq_zero_of_natDegree_lt (h.short.trans_lt (by omega))
  · intro i hi
    rw [angleRow,angular_eq ha hb]
    exact coeff_eq_zero_of_natDegree_lt (h.clock.trans_lt hi)

end J2.Discriminant
