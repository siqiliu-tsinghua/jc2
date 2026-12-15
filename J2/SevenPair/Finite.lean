module

public import J2.SevenPair.Bezout
public import J2.SevenPair.Input

/-! # Both alternatives fail for any two angular roots in characteristic 71 -/

@[expose] public section
noncomputable section
namespace J2.SevenPair.Reduction
open Check Check.Lanes Angle

variable {K : Type*} [Field K] [CharP K 71] {X Y u : K} {a : Cell} {σ : ℕ → K}

theorem source_ne (hx : Horner.val X phi = 0) : Angle.source X ≠ 0 := by
  intro hs
  have ha := first_ok (fun _ => (0:K)) X 0
  have hb := leading_ok (fun _ => (0:K)) X 0
  rw [hx] at ha
  rw [hs] at hb
  apply bezout_false (σ := fun _ => (0:K)) (x := X) (y := 0) (by decide : 71 ≤ 256) _ unit_verified
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl <;> assumption

theorem impossible (h : Input 8 X Y u) : False := by
  let σ : ℕ → K := fun _ => u
  have ha := first_ok σ X Y
  have hb := second_ok σ X Y
  have hc := shared_ok σ X Y h.source
  rw [h.left] at ha
  rw [h.right] at hb
  rcases h.alternative with hp|hq
  · have hd : Means σ X Y total 0 := hp ▸ (show Means σ X Y total (pole X Y 8 u) from total_ok σ X Y)
    apply bezout_false (σ := σ) (x := X) (y := Y) (by decide : 71 ≤ 256) _ pole_verified
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> assumption
  have hd : Means σ X Y response 0 :=
    hq ▸ (show Means σ X Y response (cubic X Y 8 u) from response_ok σ X Y)
  apply bezout_false (σ := σ) (x := X) (y := Y) (by decide : 71 ≤ 256) _ cubic_verified
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl <;> assumption

end J2.SevenPair.Reduction
