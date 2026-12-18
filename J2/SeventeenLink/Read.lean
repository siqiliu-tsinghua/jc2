module

public import J2.SeventeenLink.Gap
public import J2.Seventeen.Physical

/-! # Reading outer coefficients below the weights of all secondary roots -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W : Plane K} {z a e w J : K} {A B f p : K[X]}
    {n m i j l k b D d u c M g : ℕ}

namespace Gap
variable (h : Gap b d m D c U V P Q)
include h

/-- Test each secondary root against an individual bound. -/
theorem read_precision {N W : ℕ} (hu : ∀ t : K, t ≠ 0 → (border U).rootMultiplicity t ≤ l)
    (hm : 0 < m) (hb : m < b) (hd : 0 < d)
    (hc : c*l ≤ 2*D)
    (hl : (j+3*b)*d < k+(2*b-1)*d)
    (hk : k+2*(2*D) < N) (hw : (↑(2*D:ℕ)+k-↑(3*D:ℕ):ℤ) * ↑l < ↑(2*D:ℕ))
    (he : i+d*(j+3*m) = 1*k+d*(2*m-1)) (hn : d*(2*m)+(d*(j+3*m)+W) ≤ N) :
    AtIndex P (y K^j*Q) (2*m) W i 0 := by
  have hv : Level (dir 1 d) (y K^j*V) (j+3*b) :=
    (((bound_y _ _).pow _).mul h.right).mono (by rw [Nat.cast_add,add_mul])
  obtain ⟨B,R,hw',hr⟩ := above_level h.left hv h.nonzero h.degree (by omega) hd (N := N) hl
  have hz := (hw'.full_order (by omega) h.nonzero h.degree 0).trans h.order
  have ht := hw'.select_power hz (by omega) (by omega) hk (h.source.multiple (y K^j)) (by
    intro w hw'₀ hp
    have ht := hu w hw'₀
    rw [← hw'.full_order (by omega) h.nonzero h.degree w] at ht
    exact ⟨by exact_mod_cast (Nat.mul_le_mul_left c ht).trans hc,shrink_weight hw hp ht⟩)
  have hw₀ : Value U (y K^j*V) (2*m) N k 0 := by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,hr] using ht
  obtain ⟨hu,hp⟩ := read_at h.first
  obtain ⟨hw,hq⟩ := read_at (product h.second j)
  have ha := hw₀.next (by omega) hd (by decide : 0 < 1) hu hw he (M := W) (by omega)
  rwa [hp,hq] at ha

theorem read_bounded (hu : ∀ t : K, t ≠ 0 → (border U).rootMultiplicity t ≤ l)
    (hm : 0 < m) (hb : m < b) (hd : 0 < d)
    (hc : c*l ≤ 2*D)
    (hl : (j+3*b)*d < k+(2*b-1)*d)
    (hk : k+2*(2*D) < 400) (hw : (↑(2*D:ℕ)+k-↑(3*D:ℕ):ℤ) * ↑l < ↑(2*D:ℕ))
    (he : i+d*(j+3*m) = 1*k+d*(2*m-1)) (hn : d*(2*m)+(d*(j+3*m)+100) ≤ 400) :
    AtIndex P (y K^j*Q) (2*m) 100 i 0 :=
  h.read_precision hu hm hb hd hc hl hk hw he hn

/-- The same outer coefficient can be tested on each side. Here the
individual light weights are bounded by the entire mass outside zero. -/
theorem read (hm : 0 < m) (hb : m < b) (hd : 0 < d)
    (hc : c*(2*b-2*m) ≤ 2*D)
    (hl : (j+3*b)*d < k+(2*b-1)*d)
    (hk : k+2*(2*D) < 400) (hw : (↑(2*D:ℕ)+k-↑(3*D:ℕ):ℤ) * ↑(2*b-2*m:ℕ) < ↑(2*D:ℕ))
    (he : i+d*(j+3*m) = 1*k+d*(2*m-1)) (hn : d*(2*m)+(d*(j+3*m)+100) ≤ 400) :
    AtIndex P (y K^j*Q) (2*m) 100 i 0 := by
  refine h.read_bounded ?_ hm hb hd hc hl hk hw he hn
  intro w hw'
  have hh := Cover.two_orders h.nonzero hw'
  rw [h.degree,h.order] at hh
  omega

end Gap

namespace Marked

/-- Read an entry determined by the outer edge in the marked local table. -/
theorem zero {M : ℕ → ℕ → K} (g : Seventeen.Marked m P Q f J)
    (t : Seventeen.Values P Q M) (hi : i ≤ 8) (h : AtIndex P (y K^j*Q) (2*m) 100 i 0) :
    M i j = 0 := by
  obtain ⟨B,R,hw,he⟩ := h
  have ht : border B = border P :=
    hw.border_of_degree (by decide) (by rw [g.first]; exact g.monic.pow _)
      (by rw [g.first,natDegree_pow,g.degree]) (one_ne_zero (α := K)) (by simp)
  exact ((t i hi j).unique (g.value hw ht hi) (by omega)).trans he

theorem table (g : Seventeen.Marked m P Q f J) : ∃ M, Seventeen.Values P Q M := by
  obtain ⟨B,R,hr,hb⟩ := prepared (by rw [g.first]; exact g.monic.pow _)
    (show (border P).natDegree = 2*m by rw [g.first,natDegree_pow,g.degree])
    (by have := g.multiple; omega) (by decide : 0 < 100) Q
  exact g.values hr hb

end Marked

end J2.SeventeenLink
