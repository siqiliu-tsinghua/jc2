module

public import J2.TwoTwenty.Map

/-! # Weighted dilation of the root coefficients and the seven unknowns -/

@[expose] public section
namespace J2.TwoTwenty

variable {K : Type*} [Field K] {d n v : K} {p : Coords K} {k h : ℕ → K}

def weights (d : K) (k : ℕ → K) (i : ℕ) := k i*d^i

def Coords.turn (d : K) (p : Coords K) : Coords K :=
  ⟨p.m,p.u*d,p.y*d^2,p.c*d^2,p.l/(d^21),p.A,p.w*d⟩

theorem Coords.active.turn (hp : p.active) (hd : d ≠ 0) : (p.turn d).active := by
  simpa [Coords.active,Coords.turn,hd] using hp

theorem fourth_turn (d : K) :
    fourthForm n v (weights d k) (p.turn d) = fourthForm n v k p*d^4 := by
  have h₁ : entry1 n v (weights d k) (p.turn d) = entry1 n v k p*d := by
    simp only [entry1,Coords.turn,weights]
    ring
  have h₂ : entry2 n v (weights d k) (p.turn d) = entry2 n v k p*d^2 := by
    simp only [entry2,h₁]
    simp only [weights,Coords.turn]
    ring
  have h₃ : entry3 n v (weights d k) (p.turn d) = entry3 n v k p*d^3 := by
    simp only [entry3,h₁,h₂]
    simp only [weights,Coords.turn]
    ring
  have h₄ : entry4 n v (weights d k) (p.turn d) = entry4 n v k p*d^4 := by
    simp only [entry4,h₁,h₂,h₃]
    simp only [weights,Coords.turn]
    ring
  have ht : squared n v (weights d k) (p.turn d) = squared n v k p*d^2 := by
    simp only [squared,Coords.turn,weights]
    ring
  simp only [fourthForm,h₁,h₂,h₃,h₄,ht]
  simp only [Coords.turn]
  ring

theorem resonance_turn (d : K) (j : ℕ) :
    resonance (weights d k) (weights d h) j = resonance k h j*d^(j+2)*d^21 := by
  rw [resonance,resonance,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  have he : d^(j-i)*d^(23+i) = d^(j+2)*d^21 := by
    rw [← pow_add,← pow_add,show j-i+(23+i) = j+2+21 by omega]
  unfold weights
  linear_combination (5*((j:K)-i)-(23+i))*k (j-i)*h (23+i)*he

theorem row_turn (hd : d ≠ 0) (j : ℕ) :
    row n v (weights d k) (weights d h) (p.turn d) j = row n v k h p j*d^(j+2) := by
  have hr : (p.l/d^21)*(resonance k h j*d^(j+2)*d^21) = p.l*resonance k h j*d^(j+2) := by
    rw [mul_comm _ (d^21),← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 21 hd)]
    ring
  rw [row,resonance_turn,show (p.turn d).l = p.l/d^21 from rfl,hr,row]
  simp only [start,middle,finish,Coords.turn,weights,pow_add]
  ring

theorem System.turn (hw : System n v k h p) (hd : d ≠ 0) :
    System n v (weights d k) (weights d h) (p.turn d) := by
  refine ⟨by simp [weights,hw.unit],?_,by rw [fourth_turn,hw.fourth,zero_mul],hw.zero,?_,?_⟩
  · simp only [Coords.turn]
    linear_combination d^2*hw.square
  · have he := hw.one
    simp only [Coords.turn,start,middle,weights] at he ⊢
    linear_combination d*he
  · intro i hi
    rw [row_turn hd,hw.rows i hi,zero_mul]

end J2.TwoTwenty
