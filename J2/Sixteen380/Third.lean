module

public import J2.Sixteen380.Normalize

/-! # Exclusion for the three quintuple positions of the 4 to 5 route -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R H : Plane K} {f g A B l : K[X]} {J u v z t : K}
open scoped Classical

variable [CharZero K] [IsAlgClosed K]

theorem Five.exclude_of_test (h : Face 4 5 4 3 16 P Q f J)
    (hm : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 5)
    (hcard : (group f 5).card = 3)
    (htest : AtIndex P (vertical (nodes (group f 5)^2)*Q) 64 256 6 0) : False := by
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨t,hf,ht,L,hL,hR⟩ := Five.shape_of_card h hcard
  have ha : a ∈ group f 5 := by simp [hs]
  have hb : b ∈ group f 5 := by simp [hs]
  have hc : c ∈ group f 5 := by simp [hs]
  have hat : a ≠ t := by rintro rfl; contradiction
  have hbt : b ≠ t := by rintro rfl; contradiction
  have hct : c ≠ t := by rintro rfl; contradiction
  obtain ⟨W,hw,hv⟩ := Five.weights_of_test h hm htest
  obtain ⟨k,hk,h₁⟩ := Five.amplitude_of_face h hf ha (hv a ha)
  obtain ⟨l,hl,h₂⟩ := Five.amplitude_of_face h hf hb (hv b hb)
  obtain ⟨m,hm,h₃⟩ := Five.amplitude_of_face h hf hc (hv c hc)
  have hp : nodes (group f 5) = (X-C a)*((X-C b)*(X-C c)) := by
    simp [nodes,hs,hab,hac,hbc]
  rw [hp] at hR
  have h₄ : (derivative (nodes (group f 5))).eval a = (a-b)*(a-c) := by
    simp [hp,derivative_mul]
  have h₅ : (derivative (nodes (group f 5))).eval b = (b-c)*(b-a) := by
    simp [hp,derivative_mul,mul_comm]
  have h₆ : (derivative (nodes (group f 5))).eval c = (c-a)*(c-b) := by
    simp [hp,derivative_mul]
  rw [h₄] at h₁
  rw [h₅] at h₂
  rw [h₆] at h₃
  simp [hs,hab,hac,hbc,← add_assoc] at hw
  exact incompatible hat hbt hct h.jn hL hR hk hl hm h₁ h₂ h₃ hw

theorem Five.exclude (h : Five P Q R f J) : False :=
  Five.exclude_of_test h.toData.toFace h.masses (Five.card h) (Five.test h)

theorem third (g : Routed P Q H z 4 5 60 16 60 16 4 1 4 3 5 ⟨60,4,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h⟩ := MomentOrder.full_class g.toBranch (γ := 5) rfl rfl
    (l := 1) (by decide) (by decide) (by decide +kernel)
  exact Five.exclude h

end J2.Sixteen380
