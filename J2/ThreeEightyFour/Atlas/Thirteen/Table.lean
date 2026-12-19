module

public import J2.ThreeEightyFour.Atlas.Thirteen.Normalize
public import J2.Eighteen.Table

/-! # Reading the angular table with extra slots for the four long rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas.Thirteen
open Polynomial Discriminant TwoForty.Fifteen

variable {K : Type*} [Field K] {A B T D E F G N W : Polynomial K} {J u L a c : K} {r m n : ℕ}

open Check GD
variable {q : ℕ} {R : Polynomial K} {σ : ℕ → K}

def basis (q : ℕ) (t : ℕ) : ℕ → Term :=
  match t with
  | 0 => slot (2*q) 0
  | 1 => slot (3*q) 16
  | 2 => leadSlot q 32
  | 3 => band (8+q) 3
  | 4 => fun i => if i = 2*q then (0,0) else band (8+2*q) 4 i
  | 5 => band 16 6
  | 6 => band (16+q) 8
  | _ => band 24 10

def equations (q : ℕ) : Check.System := fun t i =>
  let v := basis q
  match t with
  | 0 =>
    let k := i + 16
    conv (v 0) (v 5) (fun _ _ => 4) k ++ conv (v 3) (v 3) (fun _ _ => -1) k
  | 1 => crossRow (v 3) (v 1) (-3) 1 i ++ crossRow (v 0) (v 4) (-2) 2 i
  | 2 => crossRow (v 3) (v 4) (-2) 1 i ++ crossRow (v 0) (v 6) (-1) 2 i ++
    crossRow (v 5) (v 1) (-3) 0 i
  | 3 => crossRow (v 0) (v 7) 0 2 i ++ crossRow (v 3) (v 6) (-1) 1 i ++
    crossRow (v 5) (v 4) (-2) 0 i
  | 4 => crossRow (v 3) (v 7) 0 1 i ++ crossRow (v 5) (v 6) (-1) 0 i
  | _ => pairRow (v 3 0) (v 1 1) 1 ++ pairRow (v 0 1) (v 4 0) (-1)

theorem read_table [CharZero K] (h : Spectrum A B T D E F G J u L a c)
    (hl : (delta A B T).natDegree ≤ 15)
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
        i + 16 by omega)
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
  top : value σ (label (8+q+48)) ≠ 0
  rows : Solution σ (equations q)


theorem wide {V : ℕ → Polynomial K} {t n : ℕ} (ht : t < 95) (hn : n < 32)
    (hd : (V t).natDegree ≤ n) (hs : V (t+1) = divX^[16] (V t)) :
    Discriminant.reads (cells V) (band n t) (V t) := by
  intro i
  unfold band
  split
  · rename_i hi
    simp [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)]
  rename_i hi
  simp only [Int.cast_one,one_mul]
  by_cases hi' : i < 16
  · exact cells_read V (by omega) hi'
  rw [show i+16*t = (i-16)+16*(t+1) by omega,cells_read V (t := t+1) (by omega) (by omega),
    hs,Eighteen.drop_coeff,Nat.sub_add_cancel (by omega)]

theorem Standard.data [CharZero K] (h : Standard q A D R B E T F G J u L a c)
    (hq : q = 4) : ∃ σ : ℕ → K, Data q σ := by
  let V : ℕ → Polynomial K
    | 0 => A
    | 1 => D
    | 2 => R
    | 3 => B
    | 4 => E
    | 5 => divX^[16] E
    | 6 => T
    | 7 => divX^[16] T
    | 8 => F
    | 9 => divX^[16] F
    | 10 => G
    | _ => divX^[16] G
  have hc := h.source.angle
  have w := h.width
  refine ⟨cells V,Companion.tables (V := V) h.companion (by omega) h.ma h.md w.da w.dd hc.za hc.zb,
    (cells_read V (t := 2) (by decide) (by omega)).trans h.scale,?_,
    read_table h.source w.limit ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [cells_read V (i := 8+q) (t := 3) (by decide) (by omega)]
    change B.coeff (8+q) ≠ 0
    rw [← w.db,coeff_natDegree,leadingCoeff_ne_zero]
    intro hz
    have hd := w.db
    rw [hz,natDegree_zero] at hd
    omega
  · exact read_slot h.ma w.da hc.za (fun i _ hi => cells_read V (t := 0) (by decide) (by omega))
  · exact read_slot h.md w.dd hc.zb (fun i _ hi => cells_read V (t := 1) (by decide) (by omega))
  · exact read_band (V := V) (t := 3) (by decide) (by omega : 8+q < 16) w.db.le
  · intro i
    by_cases hi : i = 2*q
    · simp [basis,hi,h.shear]
    · simp only [basis,ite_eq_right hi]
      exact wide (V := V) (t := 4) (n := 8+2*q) (by decide) (by omega) w.de rfl i
  · exact wide (V := V) (t := 6) (n := 16) (by decide) (by decide) w.dt rfl
  · exact wide (V := V) (t := 8) (n := 16+q) (by decide) (by omega) w.df rfl
  · exact wide (V := V) (t := 10) (n := 24) (by decide) (by decide) w.dg rfl

theorem data [CharZero K] (h : J2.ThreeEightyFour.Atlas.System q A B T D E F G a c L u J)
    (hq : q = 4) : ∃ σ : ℕ → K, Data q σ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hn⟩ := normal h hq
  exact hn.data hq

end J2.ThreeEightyFour.Atlas.Thirteen
