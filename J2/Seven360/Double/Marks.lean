module

public import J2.Seven360.Double.Opposite
public import J2.Seven348.Triple.Marks
public import J2.Good.Polynomial

/-! # The two angular corrections cannot satisfy the required relation -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Seven348.Triple Check Good IsLocalRing OneSixtyEight.Seven TwoTwentyEight.Angular

variable {O : ValuationSubring K} {σ : ℕ → K} {u v r' : K}

omit [IsAlgClosed K] in
theorem marks_red [CharP (ResidueField O) 17] (hm : Packed.monicVal (169*a) Conjugate.terms = 0)
    (ht : Red O a 7) (hn : a ≠ value σ 257) (h : Frame σ) (he : value σ 257 = value σ 263) :
    Red O (8*(value σ 269/value σ 257)) 3 ∧ Red O (8*(value σ 271/value σ 257)) 1 := by
  obtain ⟨hx,_,_⟩ := Conjugate.marks hm ht hn h he
  have h₀ : Red O (value σ 257) (8:ℕ) := by simpa using hx
  have hs := saturated h he
  have h₁ := hs.identity l6_ok
  have h₂ := hs.identity l7_ok
  rw [Horner.linear_eval] at h₁ h₂
  have hu := Horner.solve (by decide : Nat.Prime 17) h₀ (s := 3) h₁
    (by decide +kernel) (by decide +kernel)
  have hv := Horner.solve (by decide : Nat.Prime 17) h₀ (s := 1) h₂
    (by decide +kernel) (by decide +kernel)
  have hh : (8:ResidueField O) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 17];decide
  have h₃ := (Red.ofNat O 8).mul (hx.inv hh)
  rw [mul_inv_cancel₀ hh] at h₃
  constructor
  · simpa only [div_eq_mul_inv,one_mul,Nat.cast_ofNat,mul_left_comm,mul_comm,mul_assoc] using h₃.mul hu
  simpa only [div_eq_mul_inv,one_mul,Nat.cast_one,mul_left_comm,mul_comm,mul_assoc] using h₃.mul hv

theorem angular_contradiction (h : marks u r) (g : marks v r')
    (he : r+r'-6*(u+v)+10 = 0) : False := by
  obtain ⟨σ,hσ,h₁,rfl,rfl⟩ := h
  obtain ⟨τ,hτ,h₂,rfl,rfl⟩ := g
  let s : Finset K := {value σ 257,value τ 257}
  obtain ⟨O,a,hO,ha,hm,ht⟩ := Conjugate.place (s := s)
    (by unfold s;exact (Finset.card_insert_le ..).trans (by simp))
  obtain ⟨hp,hq⟩ := marks_red hm ht
    (show a ≠ value σ 257 by rintro rfl; exact ha (by simp [s])) hσ h₁
  obtain ⟨hp',hq'⟩ := marks_red hm ht
    (show a ≠ value τ 257 by rintro rfl; exact ha (by simp [s])) hτ h₂
  have hv := ((hq.add hq').sub ((Red.ofNat O 6).mul (hp.add hp'))).add (Red.ofNat O 80)
  have hh := hv.of_eq_zero (by linear_combination 8*he)
  apply (show (46:ResidueField O) ≠ 0 by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 17];decide)
  linear_combination hh

end Double

end J2.Seven360
