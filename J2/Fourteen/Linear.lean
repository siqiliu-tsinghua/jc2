module

public import J2.Fourteen.Band

/-! # Elimination and specialization of the four linear equations -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {f g w U V : R[X]} {a b c d : R} {i j n : ℕ}

theorem response_map (φ : R →+* S) (w : R[X]) (i : ℕ) :
    response (w.map φ) i = φ (response w i) := by
  simp only [response,← Polynomial.map_pow,coeff_map,map_sum,map_mul,map_sub,map_ofNat,map_add,
    map_one,map_natCast]

@[simp] theorem a₁_map (φ : R →+* S) (w : R[X]) : a₁ (w.map φ) = φ (a₁ w) := by
  simp [a₁,map_ofNat]
@[simp] theorem a₀_map (φ : R →+* S) (w : R[X]) : a₀ (w.map φ) = φ (a₀ w) := by
  simp [a₀,map_ofNat]
@[simp] theorem a₂_map (φ : R →+* S) (w : R[X]) : a₂ (w.map φ) = φ (a₂ w) := by
  simp [a₂,map_ofNat]
@[simp] theorem b₁_map (φ : R →+* S) (w : R[X]) : b₁ (w.map φ) = φ (b₁ w) := by
  simp [b₁,response_map,← Polynomial.map_pow,map_ofNat]
@[simp] theorem b₀_map (φ : R →+* S) (w : R[X]) : b₀ (w.map φ) = φ (b₀ w) := by
  simp [b₀,response_map,← Polynomial.map_pow,map_ofNat]
@[simp] theorem b₂_map (φ : R →+* S) (w : R[X]) : b₂ (w.map φ) = φ (b₂ w) := by
  simp [b₂,response_map,← Polynomial.map_pow,map_ofNat]

variable {x h N u : R}

theorem Band.map (φ : R →+* S) (he : Band w x h N u) :
    Band (w.map φ) (φ x) (φ h) (φ N) (φ u) := by
  obtain ⟨e,e₁,e₀,e₄,e₅⟩ := he
  constructor
  · rw [← map_mul,e,map_pow]
  · simpa [map_ofNat] using congrArg φ e₁
  · simpa [map_ofNat] using congrArg φ e₀
  · simpa [response_map,map_ofNat] using congrArg φ e₄
  · simpa [map_ofNat] using congrArg φ e₅

/-- Eliminate the square variable while retaining the two negative rows. -/
def elim (w : R[X]) (x h u : R) :=
  (1596^2*(w.coeff 1^2-3*w.coeff 2))*h+
    (2394*a₀ w-1596*w.coeff 1*a₁ w)*x+(2394*b₀ w-1596*w.coeff 1*b₁ w)*u

theorem Band.elim (he : Band w x h N u) : Fourteen.elim w x h u = 0 := by
  unfold Fourteen.elim
  linear_combination 2394*he.zero-1596*w.coeff 1*he.one

theorem elim_map (φ : R →+* S) :
    elim (w.map φ) (φ x) (φ h) (φ u) = φ (elim w x h u) := by
  simp [elim,map_ofNat]

end J2.Fourteen
