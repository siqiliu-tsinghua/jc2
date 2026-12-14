module

public import J2.Check.Series

/-! # A coefficient certificate for the four-moment double-root clock -/

@[expose] public section
noncomputable section
namespace J2.DoubleFour
open Polynomial

variable {K : Type*} [Field K] {d : ℕ} {A M G H : Polynomial K} {c b : K}

open Check

def bracket (H M G : Polynomial K) : Polynomial K :=
  (3*derivative H*M-H*derivative M)*G-5*(H*M)*derivative G

/-- In the boundary case of the four-moment estimate the interpolation
polynomial supplies H = A³M + cG. Center the shorter clock factor G. -/
structure System (d : ℕ) (A M G : Polynomial K) (c b : K) : Prop where
  range : 5 ≤ d ∧ d ≤ 7
  a : A.Monic
  m : M.Monic
  g : G.Monic
  da : A.natDegree = d-5
  dm : M.natDegree = 15-2*d
  dg : G.natDegree = d-3
  center : G.coeff (d-4) = 0
  bn : b ≠ 0
  equation : bracket (A^3*M+C c*G) M G = C b

def slots (A M G : Polynomial K) (c : K) (i : ℕ) : K :=
  if i < 8 then A.coeff i else if i < 16 then M.coeff (i-8)
  else if i < 24 then G.coeff (i-16) else c

def block (o n : ℕ) (center : Bool) : Series := fun i =>
  if n = i then [(1,1)] else
  if center && n-1 == i then [] else Series.slots o n i

def constant : Series := fun i => if i = 0 then atom 24 else []

def rows (d : ℕ) : Series :=
  let a := block 0 (d-5) false
  let m := block 8 (15-2*d) false
  let g := block 16 (d-3) true
  let h := (((a.prod a).prod a).prod m).plus (constant.prod g)
  ((((h.deriv.scalar 3).prod m).diff (h.prod m.deriv)).prod g).diff
    (((h.prod m).scalar 5).prod g.deriv)

theorem models_block {n o : ℕ} {center : Bool} {σ : ℕ → K} (ha : A.Monic)
    (hd : A.natDegree = n) (hc : center = true → A.coeff (n-1) = 0)
    (hs : ∀ i ≤ n, value σ (label (o+i)) = A.coeff i) :
    ModelsCoeffs σ (block o n center) A := by
  intro i
  rw [block]
  split
  next he =>
    rw [← he,← hd,ha.coeff_natDegree]
    simp [Check.eval,value_one]
  split
  next he =>
    rw [Bool.and_eq_true,beq_iff_eq] at he
    rw [← he.2,hc he.1]
    rfl
  exact ModelsCoeffs.slots hd.le hs i

theorem System.model (h : System d A M G c b) :
    ModelsCoeffs (fun x => slots A M G c (decode x)) (rows d) (C b) := by
  let σ := fun x => slots A M G c (decode x)
  obtain ⟨h₁,h₂⟩ := h.range
  have ha : ModelsCoeffs σ (block 0 (d-5) false) A := by
    refine models_block h.a h.da (by simp) ?_
    intro i hi
    unfold σ
    rw [value_label _ (by omega)]
    simp [slots,show i < 8 by omega]
  have hm : ModelsCoeffs σ (block 8 (15-2*d) false) M := by
    refine models_block h.m h.dm (by simp) ?_
    intro i hi
    unfold σ
    rw [value_label _ (by omega)]
    simp only [slots]
    split_ifs <;> first | omega | (congr 1; omega)
  have hg : ModelsCoeffs σ (block 16 (d-3) true) G := by
    refine models_block h.g h.dg (fun _ => h.center) ?_
    intro i hi
    unfold σ
    rw [value_label _ (by omega)]
    simp only [slots]
    split_ifs <;> first | omega | (congr 1; omega)
  have hc : ModelsCoeffs σ constant (C c) := by
    intro i
    rw [constant,coeff_C]
    split
    · exact eval_atom (slots A M G c) (i := 24) (by decide)
    rfl
  have hh := ((((ha.prod ha).prod ha).prod hm).plus (hc.prod hg))
  have hv := ((((hh.deriv.scalar 3).prod hm).diff (hh.prod hm.deriv)).prod hg).diff
    (((hh.prod hm).scalar 5).prod hg.deriv)
  rw [← h.equation]
  simpa only [bracket,rows,Int.cast_ofNat,map_ofNat,pow_succ,pow_zero,one_mul,mul_assoc] using hv

def others (d : ℕ) := (List.range 10).map fun i => rows d (i+1)

/-- An integer combination of the nonconstant coefficients reproduces
a nonzero multiple of the constant coefficient. -/
def valid (d : ℕ) (q : ℤ) (w : Groups) :=
  q != 0 && (add (scaleSum q (rows d 0)) (grouped (others d) w)).isEmpty

theorem System.exclude [CharZero K] {q : ℤ} {w : Groups}
    (h : System d A M G c b) (ht : valid d q w = true) : False := by
  let σ := fun x => slots A M G c (decode x)
  have hz : Zeroes σ (others d) := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    rw [show Check.eval σ _ = _ from h.model (i+1),coeff_C]
    simp
  rw [valid,Bool.and_eq_true,bne_iff_ne,List.isEmpty_iff] at ht
  have hu := congrArg (Check.eval σ) ht.2
  rw [Check.eval_add,eval_scaleSum,hz.grouped,show Check.eval σ _ = _ from h.model 0,
    coeff_C,ite_eq_left rfl,Check.eval,add_zero] at hu
  exact mul_ne_zero (Int.cast_ne_zero.mpr ht.1) h.bn hu

end J2.DoubleFour
