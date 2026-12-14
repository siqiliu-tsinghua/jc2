module

public import J2.TwoForty.Fifteen.Normalize

/-! # The full coefficient rows in a common polynomial basis -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {A B T D E F G N W : Polynomial K} {J u L a c : K} {r m n : ℕ}

open Check GD
variable {q : ℕ} {R : Polynomial K} {σ : ℕ → K}

def band (n t i : ℕ) : Term := if n < i then (0,0) else (label (i+16*t),1)

def basis (q : ℕ) (t : ℕ) : ℕ → Term :=
  match t with
  | 0 => slot (2*q) 0
  | 1 => slot (3*q) 16
  | 2 => leadSlot q 32
  | 3 => band (5+q) 3
  | 4 => fun i => if i = 2*q then (0,0) else band (5+2*q) 4 i
  | 5 => band 10 5
  | 6 => band (10+q) 6
  | _ => band 15 7

def crossRow (v w : ℕ → Term) (m n : ℤ) (i : ℕ) :=
  conv v w (fun j k => m*j+n*k+0) (i+2)

def equations (q : ℕ) : Check.System := fun t i =>
  let v := basis q
  match t with
  | 0 =>
    let k := i + if q = 4 then 10 else 11
    conv (v 0) (v 5) (fun _ _ => 4) k ++ conv (v 3) (v 3) (fun _ _ => -1) k
  | 1 => crossRow (v 3) (v 1) (-3) 1 i ++ crossRow (v 0) (v 4) (-2) 2 i
  | 2 => crossRow (v 3) (v 4) (-2) 1 i ++ crossRow (v 0) (v 6) (-1) 2 i ++
    crossRow (v 5) (v 1) (-3) 0 i
  | 3 => crossRow (v 0) (v 7) 0 2 i ++ crossRow (v 3) (v 6) (-1) 1 i ++
    crossRow (v 5) (v 4) (-2) 0 i
  | 4 => crossRow (v 3) (v 7) 0 1 i ++ crossRow (v 5) (v 6) (-1) 0 i
  | _ => pairRow (v 3 0) (v 1 1) 1 ++ pairRow (v 0 1) (v 4 0) (-1)

theorem cross_value {v w : ℕ → Term} (ha : Discriminant.reads σ v A) (hb : Discriminant.reads σ w B) (p s : ℤ) (i : ℕ) :
    rowValue σ (crossRow v w p s i) =
      ((p:Polynomial K)*(derivative A*B)+(s:Polynomial K)*(A*derivative B)).coeff (i+1) := by
  rw [crossRow,conv_radial ha hb,Int.cast_zero,zero_mul,add_zero,
    show (p:Polynomial K)*(GD.radial A*B)+(s:Polynomial K)*(A*GD.radial B) =
      X*((p:Polynomial K)*(derivative A*B)+(s:Polynomial K)*(A*derivative B)) by
      unfold GD.radial;ring,coeff_X_mul]

theorem Spectrum.corner [CharZero K] (h : Spectrum A B T D E F G J u L a c) :
    B.coeff 0*D.coeff 1-A.coeff 1*E.coeff 0 = 0 := by
  have he := congrArg (fun p : Polynomial K => p.coeff 0) h.one
  have hf := congrArg (fun p : Polynomial K => p.coeff 1) h.angle.eqn
  norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_derivative,
    TwoRoots.coeff_one_mul,h.angle.za,h.angle.zb] at he hf
  rw [h.value] at he ⊢
  linear_combination he/2-u*hf/2

theorem Spectrum.read_table [CharZero K] (h : Spectrum A B T D E F G J u L a c)
    (hl : (delta A B T).natDegree ≤ if q = 4 then 9 else 10)
    (ha : Discriminant.reads σ (basis q 0) A) (hd : Discriminant.reads σ (basis q 1) D)
    (hb : Discriminant.reads σ (basis q 3) B) (he : Discriminant.reads σ (basis q 4) E)
    (ht : Discriminant.reads σ (basis q 5) T) (hf : Discriminant.reads σ (basis q 6) F)
    (hg : Discriminant.reads σ (basis q 7) G) :
    Solution σ (equations q) := by
  have van {P : Polynomial K} {b : K} (i : ℕ) (h : P = C b) : P.coeff (i+1) = 0 := by
    rw [h];simp
  intro t i
  unfold equations
  dsimp only
  split
  · have hz := coeff_eq_zero_of_natDegree_lt (show (delta A B T).natDegree <
        i + if q = 4 then 10 else 11 by split <;> split at hl <;> omega)
    rw [delta,mul_assoc,sq,coeff_sub,coeff_ofNat_mul] at hz
    rw [append_value,conv_plain ha ht,conv_plain hb hb]
    push_cast
    linear_combination hz
  · rw [append_value,cross_value hb hd,cross_value ha he,← coeff_add]
    push_cast
    exact van (b := J*u) i (by linear_combination h.one)
  · rw [append_value,append_value,cross_value hb he,cross_value ha hf,cross_value ht hd,
      ← coeff_add,← coeff_add]
    push_cast
    exact van (b := -(J*L)) i (by rw [map_neg]; linear_combination h.two)
  · rw [append_value,append_value,cross_value ha hg,cross_value hb hf,cross_value ht he,
      ← coeff_add,← coeff_add]
    push_cast
    exact van (b := J*(a*c)) i (by linear_combination h.three)
  · rw [append_value,cross_value hb hg,cross_value ht hf,← coeff_add]
    push_cast
    exact van (b := J*a) i (by linear_combination h.four)
  · rw [append_value,row_pair,row_pair,hb,hd,ha,he]
    push_cast
    linear_combination h.corner

structure Data (q : ℕ) (σ : ℕ → K) : Prop where
  companion : Solution σ (companionRows q)
  unit : value σ (label (q-1+32)) = 1
  top : value σ (label (5+q+48)) ≠ 0
  rows : Solution σ (equations q)

theorem read_band {V : ℕ → Polynomial K} {n t : ℕ} (ht : t < 96) (hn : n < 16)
    (h : (V t).natDegree ≤ n) : Discriminant.reads (cells V) (band n t) (V t) := by
  intro i
  unfold band
  split
  · rename_i hi
    simp [coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)]
  · simp [cells_read V ht (by omega : i < 16)]

theorem Normal.data [CharZero K] (h : Normal q A D R B E T F G J u L a c)
    (hq : q = 2 ∨ q = 4) : ∃ σ : ℕ → K, Data q σ := by
  let V : ℕ → Polynomial K
    | 0 => A
    | 1 => D
    | 2 => R
    | 3 => B
    | 4 => E
    | 5 => T
    | 6 => F
    | _ => G
  have hc := h.source.angle
  have w := h.width
  refine ⟨cells V,Companion.tables (V := V) h.companion (by omega) h.ma h.md w.da w.dd hc.za hc.zb,
    (cells_read V (t := 2) (by decide) (by omega)).trans h.scale,?_,
    h.source.read_table w.limit ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [cells_read V (i := 5+q) (t := 3) (by decide) (by omega)]
    change B.coeff (5+q) ≠ 0
    rw [← w.db,coeff_natDegree,leadingCoeff_ne_zero]
    intro hz
    have hd := w.db
    rw [hz,natDegree_zero] at hd
    omega
  · exact read_slot h.ma w.da hc.za (fun i _ hi => cells_read V (t := 0) (by decide) (by omega))
  · exact read_slot h.md w.dd hc.zb (fun i _ hi => cells_read V (t := 1) (by decide) (by omega))
  · exact read_band (V := V) (t := 3) (by decide) (by omega : 5+q < 16) w.db.le
  · intro i
    by_cases hi : i = 2*q
    · simp [basis,hi,h.shear]
    · simp only [basis,ite_eq_right hi]
      exact read_band (V := V) (t := 4) (n := 5+2*q) (by decide) (by omega) w.de i
  · exact read_band (V := V) (t := 5) (n := 10) (by decide) (by decide) w.dt
  · exact read_band (V := V) (t := 6) (n := 10+q) (by decide) (by omega) w.df
  · exact read_band (V := V) (t := 7) (n := 15) (by decide) (by decide) w.dg

end J2.TwoForty.Fifteen
