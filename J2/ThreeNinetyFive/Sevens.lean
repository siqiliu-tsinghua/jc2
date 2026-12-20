module

public import J2.ThreeNinetyFive.SevenLift
public import J2.ThreeNinetyFive.SevenClock
import J2.ThreeEightyNine.Mother

/-! # The two 7:8 triple-root contributions cannot cancel -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Seventh
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f g A B R S F G : K[X]} {a b c d u v J x y z t : K} {n : ℕ}

open scoped Classical
open ThreeEightyNine.Triples

variable {p : K → K} {T₀ : Finset K}

omit [IsAlgClosed K] in
theorem quartic (hc : T₀.card = 2) (hn : 0 ∉ T₀)
    (hS : Clock 6 7 (nodes T₀^3*X) S 1) (ht : nodes T₀ = (X-C x)*(X-C y)) (hx : x ≠ 0) :
    5*(y/x)^4-22*(y/x)^3+44*(y/x)^2-22*(y/x)+5 = 0 := by
  obtain ⟨B,hb,he⟩ := factor hS hc hn
  have h := equations (nodes_monic _) ((nodes_degree _).trans hc) hb he
  rw [ht] at h
  norm_num [conv,Finset.sum_range_succ,coeff_sub,coeff_X,coeff_C] at h
  field_simp
  linear_combination h

omit [IsAlgClosed K] in
theorem compare (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hv : v ≠ 0) :
    J/(((x-y)^3*x)^4*(7*v)^11) = -(J/(((y-x)^3*y)^4*(7*(-v))^11))*(y/x)^4 := by
  have ha := sub_ne_zero.mpr hxy
  rw [show y-x=-(x-y) by ring]
  field_simp

theorem clash (h : Direct.Witness 7 8 7 6 7 3 4 1 1 1 1 f J p) : False := by
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 47)
  have hp (x : K) (hx : x ∈ group f 3) := point O (h.point x hx) h.jn
  obtain ⟨hc,_,hn,hf,L,_,hl⟩ := h.complete (by decide) (by decide) (by decide)
    (fun x hx => (hp x hx).1)
  obtain ⟨S,hS⟩ := h.clock
  rw [hf] at hS
  obtain ⟨x,y,hxy,ht⟩ := Finset.card_eq_two.mp hc
  have hx : x ∈ group f 3 := by simp [ht]
  have hy : y ∈ group f 3 := by simp [ht]
  have hx₀ : x ≠ 0 := fun e => hn (e ▸ hx)
  have hy₀ : y ≠ 0 := fun e => hn (e ▸ hy)
  have ht' : nodes (group f 3) = (X-C x)*(X-C y) := by rw [ht]; simp [nodes,hxy]
  have hh := quartic hc hn hS ht' hx₀
  have ax := (hp x hx).2.2
  have ay := (hp y hy).2.2
  have hs := (hl x hx).trans (hl y hy).symm
  rw [nodes_amplitude hx hf,ht'] at ax
  rw [nodes_amplitude hy hf,ht'] at ay
  rw [ht'] at hs
  simp [derivative_mul] at ax ay hs
  have hv : p y = -p x := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    linear_combination hs
  rw [hv] at ay
  exact conflict O ax ay (compare hx₀ hy₀ hxy (hp x hx).1) hh

end J2.ThreeNinetyFive.Seventh

namespace J2.ThreeNinetyFive
open Polynomial Residue Poles Seventh
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track5 (g : Routed P Q H z 7 8 42 7 42 7 7 1 7 6 3 ⟨42,7,[]⟩) : False := by
  have e : Direct.Grid 7 8 7 6 3 9 4 1 1 1 108 9 := by
    constructor <;> decide +kernel
  have w : Direct.Window 7 8 7 6 7 8 1 1 108 9 1 1 := by
    constructor <;> decide
  obtain ⟨f,J,p,h⟩ := Direct.witness g.toBranch rfl e w (by decide) (by decide) (by decide +kernel)
  exact clash h

end J2.ThreeNinetyFive
