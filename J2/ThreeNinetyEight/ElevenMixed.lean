module

public import J2.ThreeNinetyEight.ElevenPolar
import J2.Orbit363.Compare

/-! # Combining the double and quintuple orbits at index sixteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ExtraEleven
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q B H U V W G : Plane K} {f A Y Z : K[X]} {J z t w a b θ Λ μ ν : K}
    {M : ℕ → K[X]} {i j k h p N : ℕ}

open Orbit363
open scoped Classical

namespace Input
variable (g : Input P Q B f J M)
include g

omit [CharZero K] in
theorem value (ht : f.rootMultiplicity t = 2) :
    ∃ w : K, Value (center t P) (center t Q) 4 1024 16 w := by
  have hh : AtIndex P Q (2*33) 1024 16 ((M 0).coeff 16) := by
    simpa [Mark] using mark (g.tab 0 (by decide)) 16
  obtain ⟨w,_,hw⟩ := hh.root_sum (c := 1) (by rw [map_one,one_mul,g.first])
    one_ne_zero g.monic g.degree (by decide) (by decide) (by decide)
  have hv := hw t ((rootMultiplicity_pos g.monic.ne_zero).mp (by rw [ht]; decide))
  rw [ht] at hv
  exact ⟨_,hv⟩


theorem pair {u : K} (e : Mixed f A z t u) (hg : WeightAt G W z a θ)
    (h : Leading P Q G 2 2 0) :
    ∃ v w : K,
      Value (center z P) (center z (y K^2*G^2*Q)) 10 1024 16 v ∧
      Value (center t P) (center t Q) 4 1024 16 w ∧
      v+t^2*(t^4-z^4)^2*w = 0 := by
  obtain ⟨hp,hq⟩ := g.characters hg.grid 2 2
  have ht : AtIndex P (y K^2*G^2*Q) (2*33) 1024 16 0 := h
  obtain ⟨m,hm,hv⟩ := ht.root_sum (c := 1) (by rw [map_one,one_mul,g.first])
    one_ne_zero g.monic g.degree (by decide) (by decide) (by decide)
  have hh (x : K) (k : ℕ) (hk : 0 < k) (he : f.rootMultiplicity x = k) :
      Value (center x P) (center x (y K^2*G^2*Q)) (2*k) 1024 16 (m x) := by
    have h := hv x ((rootMultiplicity_pos g.monic.ne_zero).mp (he.symm ▸ hk))
    rwa [he] at h
  have hz := hh z 5 (by decide) (e.order rfl)
  have hy := hh t 2 (by decide) (e.order₂ rfl)
  have hv' := e.sums m hm
    (fun x hx => Cover.agree hp hq (by decide) (a := 3) (by decide)
      (by decide) (by decide) (by decide) e.nz hx hz (hh x _ (by decide) (e.order hx)) |>.symm)
    (fun x hx => Cover.agree hp hq (by decide) (a := 3) (by decide)
      (by decide) (by decide) (by decide) e.tn hx hy (hh x _ (by decide) (e.order₂ hx)) |>.symm)
    (fun x hx => g.simple (by decide : 16 ≤ 20) x (y K^2*G^2) _ (hh x 1 (by decide) hx))
  obtain ⟨w,hw⟩ := g.value (e.order₂ rfl)
  have he := (g.toFace.chart (e.order₂ rfl) (by decide)).weight_value
    (by decide +kernel) (a := 16) (b := 3) (by decide) rfl rfl (by decide) hw hy
  refine ⟨_,_,hz,hw,?_⟩
  rw [show (border (y K^2*G^2)).eval t = t^2*(t^4-z^4)^2 by
    simp [hg.edge]] at he
  rwa [← he]


theorem mixed {u : K} (e : Mixed f A z t u) : False := by
  have h₁ : large z t u ≠ 0 := by
    unfold large
    have hx := sub_ne_zero.mpr e.tx.symm
    have hy := sub_ne_zero.mpr e.zu
    simp [e.nz,hx,hy]
  have h₂ : Orbit363.small z t u ≠ 0 := by
    unfold Orbit363.small
    have hx := sub_ne_zero.mpr e.tx
    have hy := sub_ne_zero.mpr e.tu
    simp [e.tn,hx,hy]
  obtain ⟨⟨B,hB,heB⟩,⟨T,hT,ht⟩⟩ := e.factors
  obtain ⟨G,W,Z,Y,a,θ,hf,hg,hp,h₂'⟩ := g.stage e.toQuint hB (heB.trans_ne h₁)
  obtain ⟨v,w,hv,hw,he⟩ := g.pair e hg h₂'
  have hh := hf.leading hg (by decide) hv
  rw [show z^2*(4*z^3)^2 = 16*z^8 by ring] at hh
  have hd : 16*z^8 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ e.nz)
  obtain ⟨S,hS⟩ := g.clock
  refine e.incompatible hS hp (remove_scale hd hh) heB ht (by rw [mul_div_cancel₀ _ hd,he]) ?_
  obtain ⟨F,G,S,hf₁,hg,hh',hs'⟩ := (g.toFace.chart (e.order₂ rfl)
    (by decide)).contribution g.first g.second (g.toFace.centered t)
      (by decide +kernel) (a := 16) (b := 3) (by decide) rfl (d := 1) rfl
      (by decide) rfl (by decide) hT hw
  rw [Nat.cast_one,div_one] at hf₁
  have hj := DoubleTests.cubic hf₁ (ht.trans_ne h₂) (by decide) rfl (.inl rfl) hg hh' hs'
  norm_num at hj
  linear_combination hj/6


theorem exclude (e : Quint f A z) : False := by
  by_cases hn : ∃ t, f.rootMultiplicity t = 2
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨u,h⟩ := e.mixed ht
    exact g.mixed h
  exact g.alone e (not_exists.mp hn)

end Input

theorem routes (g : Routed P Q H z 2 3 99 33 88 33 11 4 11 7 k ⟨88,11,[]⟩)
    (hk : k = 2 ∨ k = 5) : False := by
  obtain ⟨A,x,e⟩ := quint g hk
  obtain ⟨_,_,_,_,_,s⟩ := input g
  exact s.exclude e

end J2.ThreeNinetyEight.ExtraEleven
