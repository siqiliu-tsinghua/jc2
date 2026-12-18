module

public import J2.TallSeventeen.Reduced
public import J2.Check.Series

/-! # Sparse equations for the normalized clock over a field of characteristic zero -/

@[expose] public section
noncomputable section
namespace J2.TallSeventeen
open Polynomial Check

variable {K : Type*} [Field K] {D B G : K[X]} {d b g k : ℕ} {c : ℤ} {q : Combo}

def slots (l n i : ℕ) : Check.Sum :=
  if i = 0 then [(1,1)] else if i ≤ n then atom (l+i-1) else []

def coords (d b : ℕ) (D B G : K[X]) (i : ℕ) : K :=
  if i < d then D.coeff (i+1) else
    if i < d+b then B.coeff (i+1-d) else G.coeff (i+1-(d+b))

theorem slot_model {l n : ℕ} {v : ℕ → K} (hl : l+n ≤ 512) (hd : D.natDegree = n)
    (hc : D.coeff 0 = 1) (hv : ∀ i, 1 ≤ i → i ≤ n → v (l+i-1) = D.coeff i) :
    ModelsCoeffs (fun x => v (decode x)) (slots l n) D := by
  intro i
  rw [slots]
  split
  · subst i; simp [Check.eval,value_one,hc]
  split
  · rw [eval_atom v (by omega),hv i (by omega) (by omega)]
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  rfl

def euler (v : Series) : Series := fun i => scaleSum i (v i)

def flow (p q r : Series) : Series :=
  let w := ((p.prod q).prod r).scalar 28
  let x := (((euler p).prod q).prod r).scalar 2
  let y := ((p.prod (euler q)).prod r).scalar 4
  let z := ((p.prod q).prod (euler r)).scalar 6
  ((w.diff x).diff y).diff z

theorem euler_model {p : Series} {σ : ℕ → K} (h : ModelsCoeffs σ p D) :
    ModelsCoeffs σ (euler p) (GD.radial D) := by
  intro i
  rw [euler,eval_scaleSum,h,GD.radial_coeff,Int.cast_natCast]

theorem flow_model {p q r : Series} {σ : ℕ → K} (hp : ModelsCoeffs σ p D)
    (hq : ModelsCoeffs σ q B) (hr : ModelsCoeffs σ r G) :
    ModelsCoeffs σ (flow p q r) (LongSeventeen.op D B G) := by
  have h₁ := ((hp.prod hq).prod hr).scalar 28
  have h₂ := (((euler_model hp).prod hq).prod hr).scalar 2
  have h₃ := ((hp.prod (euler_model hq)).prod hr).scalar 4
  have h₄ := ((hp.prod hq).prod (euler_model hr)).scalar 6
  simpa only [flow,LongSeventeen.op,Int.cast_ofNat,map_ofNat] using
    ((h₁.diff h₂).diff h₃).diff h₄

def equations (d b g : ℕ) (n : ℕ := 7) : List Check.Sum :=
  let p : Series := slots 0 d
  let q : Series := slots d b
  let r : Series := slots (d+b) g
  ((List.range n).map fun i => flow p q r (1+i)) ++
    ((List.range 2).map fun i => ((p.prod p).prod q) (1+i))

theorem Reduced.rows (h : Reduced d b g D B G) (hl : d+b+g ≤ 512) (n : ℕ) :
    Zeroes (fun x => coords d b D B G (decode x)) (equations d b g n) := by
  let v := coords d b D B G
  have hp := slot_model (v := v) (l := 0) (by omega) h.dd h.di (by
    intro i hi hu
    simp only [v,coords,ite_eq_left (show 0+i-1 < d by omega)]
    rw [show 0+i-1+1 = i by omega])
  have hq := slot_model (v := v) (l := d) (by omega) h.db h.bi (by
    intro i hi hu
    simp only [v,coords,ite_eq_right (show ¬d+i-1 < d by omega),
      ite_eq_left (show d+i-1 < d+b by omega)]
    rw [show d+i-1+1-d = i by omega])
  have hr := slot_model (v := v) (l := d+b) hl h.dg h.gi (by
    intro i hi hu
    simp only [v,coords,ite_eq_right (show ¬d+b+i-1 < d by omega),
      ite_eq_right (show ¬d+b+i-1 < d+b by omega)]
    rw [show d+b+i-1+1-(d+b) = i by omega])
  refine ((flow_model hp hq hr).rows (a := 1) (b := n) ?_).append
    (((hp.prod hp).prod hq).rows (a := 1) (b := 2) ?_)
  · obtain ⟨a,ha⟩ := h.eqn
    intro i hi _
    rw [ha,coeff_C,ite_eq_right (by omega)]
  intro i hi hu
  rw [← sq]
  rcases (by omega : i = 1 ∨ i = 2) with rfl|rfl
  · exact h.first
  exact h.second

theorem Reduced.exclude_length [CharZero K] (h : Reduced d b g D B G) (hl : d+b+g ≤ 512) (n : ℕ)
    (hd : 0 < d) (hs : checks (equations d b g n) (0,1,[(label (d-1)^k,1)]) c q = true) :
    False := by
  have he := (h.rows hl n).check hs
  change Check.eval (fun x => coords d b D B G (decode x)) [(label (d-1)^k,1)] = 0 at he
  rw [Check.eval,Check.eval,Int.cast_one,one_mul,add_zero,Check.value_pow,
    value_label _ (by omega),coords,ite_eq_left (show d-1 < d by omega),Nat.sub_add_cancel hd,
    ← h.dd,coeff_natDegree] at he
  have hn : D ≠ 0 := fun hz => one_ne_zero (h.di.symm.trans (by rw [hz,coeff_zero]))
  exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn) he

theorem Reduced.exclude [CharZero K] (h : Reduced d b g D B G) (hl : d+b+g ≤ 8)
    (hd : 0 < d) (hs : checks (equations d b g) (0,1,[(label (d-1)^k,1)]) c q = true) :
    False := h.exclude_length (by omega) 7 hd hs

end J2.TallSeventeen
