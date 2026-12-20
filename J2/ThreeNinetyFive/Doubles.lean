module

public import J2.ThreeNinetyFive.DoubleClock
import J2.ThreeEightyNine.Mother

/-! # The three double roots on the fourth path require three distinct values -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Doubles
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b c d e J u v : K} {f g A B L S : K[X]} {i j : ℕ}

open scoped Classical
open ThreeEightyNine.Triples
variable {T₀ : Finset K} {x₁ x₂ x₃ : K}

omit [IsAlgClosed K] in
theorem distinct (h : Equations a b c d e) (hn : x₁ ≠ x₂) (hs : x₁+x₂+x₃ = -a)
    (hx : x₁^3+a*x₁^2+b*x₁+c = 0) (hy : x₂^3+a*x₂^2+b*x₂+c = 0)
    (hz : x₃^3+a*x₃^2+b*x₃+c = 0) :
    x₁^3*(3*x₁^2+2*a*x₁+b) ≠ x₂^3*(3*x₂^2+2*a*x₂+b) := by
  intro he
  have ⟨ha,hb⟩ := h.classify
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hr : a^3*(x₁-x₂)*(a+2*x₁+2*x₂) = 0 := by
      linear_combination 49/5*((3*x₁^2-a*x₁+3*a^2/7)*hx -
        (3*x₂^2-a*x₂+3*a^2/7)*hy-he)
    have hl := (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (pow_ne_zero 3 ha) (sub_ne_zero.mpr hn))
    have hh : x₃ = -a/2 := by linear_combination hs-hl/2
    rw [hh] at hz
    apply pow_ne_zero 3 ha
    linear_combination 392*hz
  · have hr : a^3*(x₁-x₂)*(x₁+x₂) = 0 := by
      linear_combination 49/5*(he-(3*x₁^2-a*x₁+a^2/7)*hx +
        (3*x₂^2-a*x₂+a^2/7)*hy)
    have hl := (mul_eq_zero.mp hr).resolve_left (mul_ne_zero (pow_ne_zero 3 ha) (sub_ne_zero.mpr hn))
    have hh : x₃ = -a := by linear_combination hs-hl
    rw [hh] at hz
    apply pow_ne_zero 3 ha
    linear_combination -49/18*hz

omit [IsAlgClosed K] in
theorem repeat_color (h₁ : Color x₁) (h₂ : Color x₂) (h₃ : Color x₃) :
    x₁ = x₂ ∨ x₁ = x₃ ∨ x₂ = x₃ := by
  unfold Color at *
  by_cases hx : x₁ = x₂
  · exact .inl hx
  by_cases hy : x₁ = x₃
  · exact .inr (.inl hy)
  have hp : (x₁-x₂)*(x₁+x₂-2) = 0 := by linear_combination (h₁-h₂)/3
  have hq : (x₁-x₃)*(x₁+x₃-2) = 0 := by linear_combination (h₁-h₃)/3
  right; right
  linear_combination (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hx) -
    (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hy)

omit [IsAlgClosed K] in
theorem clash (h : Clock 6 7 (nodes T₀^2*X) S 1) (hc : T₀.card = 3) (hn : 0 ∉ T₀)
    (hw : ∀ z ∈ T₀, ∃ t, Color t ∧ z^3*(derivative (nodes T₀)).eval z*((t+1)*(3*t+1)) = w)
    (hw' : w ≠ 0) : False := by
  obtain ⟨B,hb,he⟩ := factor h hc hn
  have hd := (nodes_degree T₀).trans hc
  have hm := nodes_monic T₀
  have ha := equations hm hd (nodes_eval hn) hb he
  have hF := cubic hm hd
  let a := (nodes T₀).coeff 2
  let b := (nodes T₀).coeff 1
  let c := (nodes T₀).coeff 0
  have eq (z : K) (hz : z ∈ T₀) : z^3+a*z^2+b*z+c = 0 := by
    have h₀ : (nodes T₀).eval z = 0 := by simp [nodes_split hz]
    conv_lhs at h₀ => rw [hF]
    simpa [a,b,c] using h₀
  have aux (z : K) (hz : z ∈ T₀) :
      ∃ t, Color t ∧ z^3*(3*z^2+2*a*z+b)*((t+1)*(3*t+1)) = w := by
    obtain ⟨t,ht,ht'⟩ := hw z hz
    have hh : (derivative (nodes T₀)).eval z = 3*z^2+2*a*z+b := by
      conv_lhs => rw [hF]
      simp [derivative_pow,map_ofNat,a,b]
      ring
    exact ⟨t,ht,by rw [← hh,ht']⟩
  obtain ⟨x,y,z,hxy,hxz,hyz,ht⟩ := Finset.card_eq_three.mp hc
  have hx : x ∈ T₀ := by simp [ht]
  have hy : y ∈ T₀ := by simp [ht]
  have hz : z ∈ T₀ := by simp [ht]
  have hs : x+y+z = -a := by
    have hL : nodes T₀ = (X-C x)*((X-C y)*(X-C z)) := by
      rw [ht]; simp [nodes,hxy,hxz,hyz]
    unfold a
    rw [hL]
    norm_num [conv,Finset.sum_range_succ,coeff_sub,coeff_C,coeff_X]
    ring
  obtain ⟨d,hd,hd'⟩ := aux x hx
  obtain ⟨e,he,he'⟩ := aux y hy
  obtain ⟨u,hu,hu'⟩ := aux z hz
  rcases repeat_color hd he hu with rfl|rfl|rfl
  · exact distinct ha hxy hs (eq x hx) (eq y hy) (eq z hz)
      (mul_right_cancel₀ (right_ne_zero_of_mul (hd'.trans_ne hw')) (hd'.trans he'.symm))
  · exact distinct ha hxz (by linear_combination hs) (eq x hx) (eq z hz) (eq y hy)
      (mul_right_cancel₀ (right_ne_zero_of_mul (hd'.trans_ne hw')) (hd'.trans hu'.symm))
  · exact distinct ha hyz (by linear_combination hs) (eq y hy) (eq z hz) (eq x hx)
      (mul_right_cancel₀ (right_ne_zero_of_mul (he'.trans_ne hw')) (he'.trans hu'.symm))

end J2.ThreeNinetyFive.Doubles

namespace J2.ThreeNinetyFive
open Polynomial Residue Poles Doubles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track4 (g : Routed P Q H z 5 8 42 7 42 7 7 1 7 6 2 ⟨42,7,[]⟩) : False := by
  have e : Direct.Grid 5 8 7 6 2 17 5 1 6 4 438 17 := by
    constructor <;> decide +kernel
  have w : Direct.Window 5 8 7 6 7 8 6 4 438 17 1 2 := by
    constructor <;> decide
  obtain ⟨f,J,p,h⟩ := Direct.witness g.toBranch rfl e w (by decide) (by decide) (by decide +kernel)
  have hv (z : K) (hz : z ∈ group f 2) := color (h.point z hz) h.jn
  obtain ⟨hc,_,hn,hf,L,hL,hl⟩ := h.complete (by decide) (by decide) (by decide)
    (fun z hz => (hv z hz).1)
  obtain ⟨S,hS⟩ := h.clock
  rw [hf] at hS
  refine clash hS hc hn (w:=16*J/(5*L^5)) ?_ (by simp [h.jn,hL])
  intro z hz
  obtain ⟨_,t,ht,he⟩ := hv z hz
  rw [nodes_amplitude hz hf,eval_X] at he
  refine ⟨t,ht,?_⟩
  rw [eq_div_iff (by simp [hL]),← hl z hz,← he]
  ring

end J2.ThreeNinetyFive
