module

public import J2.FiveSimple.Jet

/-! # Reducing the clock equations to one cubic -/

@[expose] public section
noncomputable section
namespace J2.FiveSimple
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f L S T : K[X]} {a b c x y z : K}

/-- Rescale the three coefficients by e = a + 8c/(a²−4b). -/
def cubic (x : K) := 5*x^3-40*x^2+110*x-108

def disc (x : K) := -(10*x^2-40*x+60)/3

def middle (x : K) := (x^2-disc x)/4

def last (x : K) := (1-x)*disc x/8

def Shape (a b c : K) :=
  ∃ e x : K, e ≠ 0 ∧ a = e*x ∧ b = e^2*middle x ∧ c = e^3*last x ∧ cubic x = 0

theorem shape (hc : c ≠ 0) (hf : form9 a b c = 0) (hg : form10 a b c = 0) : Shape a b c := by
  let d := a^2-4*b
  have hb : b = (a^2-d)/4 := by unfold d; ring
  rw [hb] at hf hg
  have hd : d ≠ 0 := by
    intro hz
    rw [hz] at hf
    apply mul_ne_zero (by norm_num : (4096:K) ≠ 0) (pow_ne_zero 3 hc)
    unfold form9 at hf
    linear_combination hf
  let e := a+8*c/d
  have he : c = (e-a)*d/8 := by unfold e; field_simp; ring
  rw [he] at hf hg
  unfold form9 at hf
  unfold form10 at hg
  have hu : -a*d+4*d*e+8*e^3 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hd)
    rw [mul_zero]
    linear_combination hf
  have hv : 10*a^2-40*a*e+3*d+60*e^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hd)
    rw [mul_zero]
    linear_combination -hg-10*a*hf
  have hn : e ≠ 0 := by
    intro hz
    rw [hz] at hu hv
    have ha : a = 0 := by simpa [hd] using hu
    rw [ha] at hv
    norm_num [hd] at hv
  let x := a/e
  have ha : a = e*x := by unfold x; field_simp
  rw [ha] at hu hv
  have hδ : d = e^2*disc x := by unfold disc; linear_combination hv/3
  refine ⟨e,x,hn,ha,?_,?_,?_⟩
  · rw [hb,ha,hδ]; unfold middle; ring
  · rw [he,ha,hδ]; unfold last; ring
  · rw [hδ] at hu
    apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    rw [mul_zero]
    unfold cubic
    unfold disc at hu
    linear_combination 3*hu/2

end J2.FiveSimple
