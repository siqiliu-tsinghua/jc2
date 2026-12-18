module

public import J2.ThreeSixty.Control
public import J2.Six56.Column

/-! # The degree-six moment on a double cover with two additional horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open Six56

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

private theorem test_six (h : Face 5 6 5 3 15 P Q f J) (hx : z ≠ 0)
    (ho : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 6)
    (hb : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1) (hz : f.IsRoot 0)
    (hp : Cover.Character 5 2 25 P) (hq : Cover.Character 5 2 30 Q)
    (ht : RatioMoment.Control P Q 75 25 30) :
    Vanishes (center z P) (center z (vertical (Six56.weight z 6)*Q)) 30 128 8 := by
  have hcard : (Poles.group f 6).card ≤ 2 := by
    have hu := (rootMultiplicity_pos h.monic.ne_zero).mpr hz
    have h₀ := hb 0 (by simpa using (pow_ne_zero 2 hx).symm)
    have hd := MomentOrder.group_lt h.monic.ne_zero hu (k := 6) (by omega)
    rw [h.degree] at hd
    omega
  have ht' : RatioMoment.Control (P^1) (Q^1) (1*(5*15)) (1*(5*5)) (6*5*1) := by simpa
  have hx' := RatioMoment.quiet_group h ht' (l := 1) (fun t => by
    by_cases he : t^2 = z^2
    · exact .inr (ho _ he)
    exact .inl (hb _ he)) (by decide) (by decide) (by decide)
    (by decide +kernel) (a := 4) (b := 5) (by decide) rfl hcard
    (N := 128) (i := 7) (by decide) (by decide) (by decide) (by decide +kernel)
  have hh := ht'.test (N := 128) (i := 8) (by decide)
    (fun j hj => hx' j (by omega)) (Six56.degree z 6).le (by decide)
  rw [pow_one,pow_one] at hh
  obtain ⟨B,W,hw,he⟩ := hh
  have hu := hw.border_of_degree (by decide) (h.monic.pow 5) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  refine Cover.orbit_zero (r := 5) (m := 15) hw hu h.monic h.degree hz (by decide)
    hp (Six56.character hq _) (by decide) (a := 1) (by decide) (by decide)
    (by decide) (by decide) hx (ho _ rfl) ho ?_ he
  intro t ht hn
  rw [show f.rootMultiplicity t = 1 by have := hb t hn; omega]
  exact fun _ hv => Six56.simple h le_rfl hv

theorem six (g : Routed P Q H z 5 6 45 15 35 15 5 2 5 3 6 ⟨35,5,[]⟩) : False := by
  obtain ⟨U,V,J,h,hp,hq,hd⟩ := controlled g.toBranch g.centered
    (by decide) (by decide) rfl (e := 10) rfl
  obtain ⟨t,ht,ho,hb⟩ := g.toBranch.orbit_bound (l := 1) (by decide) (by decide +kernel)
  have hz := (rootMultiplicity_pos h.monic.ne_zero).mp (Cover.positive_zero g.toBranch).1
  have hv := test_six h ht ho hb hz hp hq hd
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero t
  rw [ho _ rfl] at hG
  have hg : ((X+C t)^(6/2)*X^(6%2)).eval t ≠ 0 := by
    simp [show t+t ≠ 0 by rw [← two_mul]; exact mul_ne_zero (by norm_num) ht]
  obtain ⟨A,B,S,he,hd,hr,hs⟩ := MomentOrder.leading
    (h.chart (ho t rfl) (by decide)) h.first h.second (h.centered t)
    (a := 4) (b := 5) (l := 1) (by decide +kernel) (by decide) rfl (by decide) rfl (by decide)
    (factor (z := t) rfl 6) hg rfl (by decide) hG hv
  exact residue he (by norm_num [h.jn]) hd hs hr

end J2.ThreeSixty
