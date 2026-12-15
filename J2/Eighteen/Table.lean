module

public import J2.Eighteen.Normalize

/-! # Coefficient rows for the 17/13 split, including the last three cubic coefficients -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {A B T D E F G N W : Polynomial K} {J u L a c : K} {r m n : ℕ}

open Check GD
variable {R : Polynomial K} {σ : ℕ → K}


open TwoForty.Fifteen

def basis (t : ℕ) : ℕ → Term :=
  match t with
  | 0 => slot 4 0
  | 1 => slot 6 16
  | 2 => leadSlot 2 32
  | 3 => band 8 3
  | 4 => fun i => if i = 4 then (0,0) else band 10 4 i
  | 5 => band 12 5
  | 6 => band 14 6
  | _ => band 18 7

def equations : Check.System := fun t i =>
  let v := basis
  match t with
  | 0 =>
    let k := i + 13
    conv (v 0) (v 5) (fun _ _ => 4) k ++ conv (v 3) (v 3) (fun _ _ => -1) k
  | 1 => crossRow (v 3) (v 1) (-3) 1 i ++ crossRow (v 0) (v 4) (-2) 2 i
  | 2 => crossRow (v 3) (v 4) (-2) 1 i ++ crossRow (v 0) (v 6) (-1) 2 i ++
    crossRow (v 5) (v 1) (-3) 0 i
  | 3 => crossRow (v 0) (v 7) 0 2 i ++ crossRow (v 3) (v 6) (-1) 1 i ++
    crossRow (v 5) (v 4) (-2) 0 i
  | 4 => crossRow (v 3) (v 7) 0 1 i ++ crossRow (v 5) (v 6) (-1) 0 i
  | _ => pairRow (v 3 0) (v 1 1) 1 ++ pairRow (v 0 1) (v 4 0) (-1)

theorem read_table [CharZero K] (h : Spectrum A B T D E F G J u L a c)
    (hl : (delta A B T).natDegree ≤ 12)
    (ha : Discriminant.reads σ (basis 0) A) (hd : Discriminant.reads σ (basis 1) D)
    (hb : Discriminant.reads σ (basis 3) B) (he : Discriminant.reads σ (basis 4) E)
    (ht : Discriminant.reads σ (basis 5) T) (hf : Discriminant.reads σ (basis 6) F)
    (hg : Discriminant.reads σ (basis 7) G) :
    Solution σ (equations) := by
  have van {P : Polynomial K} {b : K} (i : ℕ) (h : P = C b) : P.coeff (i+1) = 0 := by
    rw [h];simp
  intro t i
  unfold equations
  dsimp only
  split
  · have hz := coeff_eq_zero_of_natDegree_lt (show (delta A B T).natDegree <
        i + 13 by omega)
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

structure Data (σ : ℕ → K) : Prop where
  companion : Solution σ (companionRows 2)
  unit : value σ (label (1+32)) = 1
  top : value σ (label (8+48)) ≠ 0
  rows : Solution σ (equations)

theorem drop_coeff (P : Polynomial K) (j k : ℕ) :
    (divX^[k] P).coeff j = P.coeff (j+k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',coeff_divX,ih,show j+1+k = j+(k+1) by omega]

theorem Standard.data [CharZero K] (h : Standard A D R B E T F G J u L a c) : ∃ σ : ℕ → K, Data σ := by
  let V : ℕ → Polynomial K
    | 0 => A
    | 1 => D
    | 2 => R
    | 3 => B
    | 4 => E
    | 5 => T
    | 6 => F
    | 7 => G
    | _ => divX^[16] G
  have hc := h.source.angle
  have w := h.width
  refine ⟨cells V,Companion.tables (V := V) h.companion (by decide) h.ma h.md w.da w.dd hc.za hc.zb,
    (cells_read V (t := 2) (by decide) (by decide)).trans h.scale,?_,
    read_table h.source w.limit ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [cells_read V (i := 8) (t := 3) (by decide) (by decide)]
    change B.coeff 8 ≠ 0
    rw [← w.db,coeff_natDegree,leadingCoeff_ne_zero]
    intro hz
    have hd := w.db
    rw [hz,natDegree_zero] at hd
    contradiction
  · exact read_slot h.ma w.da hc.za (fun i _ hi => cells_read V (t := 0) (by decide) (by omega))
  · exact read_slot h.md w.dd hc.zb (fun i _ hi => cells_read V (t := 1) (by decide) (by omega))
  · exact read_band (V := V) (t := 3) (by decide) (by decide : 8 < 16) w.db.le
  · intro i
    by_cases hi : i = 4
    · simp [basis,hi,h.shear]
    · simp only [basis,ite_eq_right hi]
      exact read_band (V := V) (t := 4) (n := 10) (by decide) (by decide) w.de i
  · exact read_band (V := V) (t := 5) (n := 12) (by decide) (by decide) w.dt
  · exact read_band (V := V) (t := 6) (n := 14) (by decide) (by decide) w.df
  · intro i
    simp only [basis,band]
    split
    · rename_i hi
      simp [coeff_eq_zero_of_natDegree_lt (w.dg.trans_lt hi)]
    rename_i hi
    simp only [Int.cast_one,one_mul]
    by_cases hi' : i < 16
    · exact cells_read V (t := 7) (by decide) hi'
    rw [show i+16*7 = (i-16)+16*8 by omega,cells_read V (t := 8) (by decide) (by omega)]
    change (divX^[16] G).coeff (i-16) = _
    rw [drop_coeff,Nat.sub_add_cancel (by omega)]

end J2.Eighteen
