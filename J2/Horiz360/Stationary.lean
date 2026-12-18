module

public import J2.Horiz360.AtRoot
public import J2.Fourteen23.Finish

/-! # Vanishing of the first two variations for the tilted fourteenfold corner -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RationalMinors Minors Fourteen23

omit [CharZero K] [IsAlgClosed K] in
private theorem head_mul (ha : X^i ∣ A) (hb : X^j ∣ D) :
    (A*D).coeff (i+j) = A.coeff i*D.coeff j := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  have hh (p : K[X]) (d : ℕ) : (X^d*p).coeff d = p.coeff 0 := by
    simpa using coeff_X_pow_mul p d 0
  rw [mul_mul_mul_comm,← pow_add,hh,hh,hh]
  simp [coeff_zero_eq_eval_zero]

namespace Frame
variable (h : Frame P Q B f J M)
include h

theorem quiet (hz : (M 1).coeff 11 = 0) : LocalQuiet P Q f J := by
  have he : X^22 ∣ (principal M 2).det := by
    rw [two]
    refine dvd_sub ?_ ?_
    · simpa only [← pow_add] using mul_dvd_mul (h.early (by decide : 0 ≤ 2))
        (h.early (by decide : 2 ≤ 2))
    simpa only [← pow_add] using mul_dvd_mul (h.early (by decide : 1 ≤ 2))
      (h.early (by decide : 1 ≤ 2))
  have he' := h.bound he
  rw [two,coeff_sub] at he'
  have ht : (M 0).coeff 10*(M 2).coeff 12-(M 1).coeff 11*(M 1).coeff 11 = 0 := by
    rw [← head_mul (h.early (by decide : 0 ≤ 2)) (h.early (by decide : 2 ≤ 2)),
      ← head_mul (h.early (by decide : 1 ≤ 2)) (h.early (by decide : 1 ≤ 2))]
    exact he'
  rw [hz,zero_mul,sub_zero] at ht
  have hx := (mul_eq_zero.mp ht).resolve_left h.base
  have h₁ := h.next (by decide : 1 ≤ 2)
  have h₂ := h.next (by decide : 2 ≤ 2)
  rw [pow_one,hz] at h₁
  rw [hx] at h₂
  exact ⟨h.branch,h₁,h₂⟩

theorem contradiction : False := by
  let a := (M 1).coeff 11/(M 0).coeff 10
  let p : K[X] := C a*X
  have hp : p.eval 0 = 0 := by simp [p]
  obtain ⟨L,u,he⟩ := RationalMinors.shift h.table (by decide) p
  have ht : Delay L := by
    unfold Delay
    rw [he 2 (by decide) (by decide)]
    exact h.bound
  have hh : Frame (translateY p P) (translateY p Q) (translateY p B) f J L :=
    ⟨⟨h.branch.full.move hp,h.branch.root,h.branch.other,h.branch.src.change _⟩,u,ht⟩
  have h₀ : Hankel.Read P Q B 40 256 (M 0) := by simpa using h.table 0 (by decide)
  have h₁ : Hankel.Read P (y K*Q) B 40 256 (M 1) := by simpa using h.table 1 (by decide)
  have hu : Hankel.Read (translateY p P) (y K*translateY p Q) (translateY p B) 40 256
      (M 1 + -p*M 0) := by
    convert (moved h₁ (by decide) p).add (mult (moved h₀ (by decide) p) (-p)) using 2
    simp only [map_mul,translateY,subst_y,map_neg]
    ring
  have hu' : Hankel.Read (translateY p P) (y K*translateY p Q) (translateY p B) 40 256
      (L 1) := by simpa using u 1 (by decide)
  have hx := X_pow_dvd_iff.mp (read_congr hu' hu rfl) 11 (by decide)
  rw [coeff_sub,sub_eq_zero,coeff_add,neg_mul,coeff_neg,show p = C a*X from rfl,
    mul_assoc,coeff_C_mul,coeff_X_mul,
    show a*(M 0).coeff 10 = (M 1).coeff 11 from div_mul_cancel₀ _ h.base,add_neg_cancel] at hx
  obtain ⟨_,_,hs⟩ := (hh.quiet hx).light
  exact hs.impossible

end Frame

end J2.Horiz360
