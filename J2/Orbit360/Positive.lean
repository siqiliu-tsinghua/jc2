module

public import J2.Orbit360.IntegralRow

/-! # A single radial dilation makes every positive row integral -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Check

namespace Board
variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F D : K[X]}
    {J z p e : K} {σ : ℕ → K} {f g : Grid}
    {i j k l m n r s : ℕ}

open Good IsLocalRing
variable {O : ValuationSubring K} {α β a b : K} {α₀ β₀ : ResidueField O}

theorem radial (h : Profile E G U L A J F D) (hl : Lead E G J z p e)
    (hf : F.coeff 0 = 1) (δ : K) :
    Profile (dilate δ 1 1 E) (dilate δ 1 1 G) (dilate δ 1 1 U)
        (dilate δ 1 1 L) (dilate δ 1 1 A) J (Good.dilate δ F) (Good.dilate δ D) ∧
      Lead (dilate δ 1 1 E) (dilate δ 1 1 G) J z p e ∧ (Good.dilate δ F).coeff 0 = 1 := by
  refine ⟨by simpa using h.scale δ 1 1,?_,by simp [Good.coeff_dilate,hf]⟩
  refine ⟨hl.root,hl.simple,hl.pair,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [entry_dilate,pow_zero,one_pow,mul_one,one_mul,hl.e1,hl.e2,hl.e3,
      hl.e4,hl.g1,hl.g2,hl.g3,hl.g4,hl.g5,hl.last]

theorem radial_row (δ : K) (n k : ℕ) :
    row (dilate δ 1 1 E) (dilate δ 1 1 G) (dilate δ 1 1 U)
      (dilate δ 1 1 L) (dilate δ 1 1 A) (Good.dilate δ F) (Good.dilate δ D) n k =
      row E G U L A F D n k * δ^n := by
  rw [row,row,scale_power,scale_power,← map_pow]
  simp only [entry_dilate,Good.coeff_dilate,one_pow,one_mul,ite_mul,zero_mul,mul_comm (δ^n)]

theorem radial_data (δ : K) (i : ℕ) :
    data (dilate δ 1 1 E) (dilate δ 1 1 G) (dilate δ 1 1 U)
      (dilate δ 1 1 L) (dilate δ 1 1 A) (Good.dilate δ F) (Good.dilate δ D) J z p e i =
      data E G U L A F D J z p e i * δ^(i/50) := by
  rw [data,data,radial_row]
  split_ifs <;> first | rfl | rw [zero_mul] | rw [show i/50 = 0 by omega,pow_zero,mul_one]

def active (i : ℕ) : Bool :=
  let n := i/50
  let k := i%50
  k < 45 && (k ≥ 7 || 3*k ≤ 12+n) && (k ≥ 14 || 3*(k-7) ≤ 16+n) && (k != 44 || n < 4)

theorem used (h : Profile E G U L A J F D) {i : ℕ} (hi : 50 ≤ i) (hj : i < 250)
    (hu : data E G U L A F D J z p e i = 1) : active i = true := by
  rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),row] at hu
  simp only [active,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
  have he (l) : entry E (i/50) l = 1 → 3*l ≤ 12+i/50 := by
    intro hx
    by_contra hh
    exact zero_ne_one ((h.left _ _ (by omega)).symm.trans hx)
  have hg (l) : entry G (i/50) l = 1 → 3*l ≤ 16+i/50 := by
    intro hx
    by_contra hh
    exact zero_ne_one ((h.right _ _ (by omega)).symm.trans hx)
  split_ifs at hu
  · have := he _ hu; omega
  · have := hg _ hu; omega
  all_goals try omega
  · by_cases hn : i/50 = 4
    · rw [hn,h.short] at hu; exact (zero_ne_one hu).elim
    omega
  exact (zero_ne_one hu).elim

theorem fit [IsAlgClosed K] (d : ℕ → K) (hh : ∀ t < 50, d t ∈ O)
    (he : ∀ t, 250 ≤ t → d t = 0) :
    ∃ δ : K, δ ∈ O ∧ (∀ t, d t*δ^(t/50) ∈ O) ∧
      (δ = 1 ∨ ∃ i, 50 ≤ i ∧ i < 250 ∧ d i*δ^(i/50) = 1) := by
  let w : Fin 200 ⊕ Unit → ℕ := Sum.elim (fun i => (i.val+50)/50) (fun _ => 1)
  let v : Fin 200 ⊕ Unit → K := Sum.elim (fun i => d (i.val+50)) (fun _ => 1)
  have hw (i) : 0 < w i := by cases i <;> simp [w]
  obtain ⟨δ,_,hd,i,hi⟩ := weighted O v w hw ⟨.inr (),one_ne_zero⟩
  refine ⟨δ,by simpa [w,v] using hd (.inr ()),fun t => ?_,?_⟩
  · by_cases ht : t < 50
    · rw [show t/50 = 0 by omega,pow_zero,mul_one]; exact hh _ ht
    by_cases hn : 250 ≤ t
    · rw [he _ hn,zero_mul]; exact O.zero_mem
    simpa only [v,w,Sum.elim_inl,Nat.sub_add_cancel (by omega : 50 ≤ t)] using
      hd (.inl ⟨t-50,by omega⟩)
  cases i with
  | inr _ => left; simpa [v,w] using hi
  | inl i => exact .inr ⟨i.val+50,by omega,by omega,hi⟩

end Board

end J2.Orbit360
