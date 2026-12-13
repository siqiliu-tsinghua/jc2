module

public import J2.TwoSeven.Quotient

/-! # The single sevenfold corner in the joint chart -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K}

theorem localJac_dilate_eq (E F : ℤ) (P Q : Plane K) (t u a b : K) :
    localJac E F (dilate t u a P) (dilate t u b Q) =
      C (a*b*u)*subst (C t*x K) (C u*y K) (localJac E F P Q) := by
  rw [dilate,dilate,localJac_scale]
  simp [localJac,radial,pderiv_subst,x,y]
  ring

namespace TwoSeven
open Check OneSixtyEight.Seven Residue

variable {σ : ℕ → K} {h J s : K} {e : ℕ} {z : ℕ → K}

def edge (e : ℕ) (P : Plane K) (i : ℕ) := entry P i (7*e-2*i)

theorem Strip.edge_read (g : Strip P e h) {i j : ℕ} (he : 2*i+j = 7*e) :
    entry (angular e P) 0 j = edge e P i := by
  have hz : zoom 1 2 P = x K^(7*e)*angular e P := zoom_eq g.low
  have hp := entry_zoom 1 (by decide : 0 < 2) P i j
  have hp' := entry_pad (angular e P) 0 j (7*e)
  rw [Nat.zero_add] at hp'
  rw [hz,one_mul,he,hp'] at hp
  rw [hp,edge,show 7*e-2*i=j by omega]

theorem Strip.edge_zero (g : Strip P e h) : edge e P 0 = 1 := by
  have he := g.window.lead 0
  rw [Nat.add_zero,g.edge_read (i := 0) (by omega)] at he
  simpa using he

theorem Joint.top (g : Joint P Q h J) (s : K) {i j : ℕ} (he : 2*i+j = 35) :
    entry (y K*localJac 8 12 (dilate s 1 1 P) (dilate s 1 1 Q)) i j =
      if 17 = i ∧ 1 = j then -(J*s^17) else 0 := by
  rw [localJac_dilate_eq,g.equation]
  have hh : y K*(C ((1:K)*1*1)*subst (C s*x K) (C 1*y K) (C J*x K^17*line K^5)) =
      x K^17*(C (J*s^17)*y K*(C s*x K-1)^5) := by
    simp [line]
    ring
  rw [hh]
  split
  next hi =>
    obtain ⟨rfl,rfl⟩ := hi
    rw [show 17 = 0+17 from rfl,entry_pad,entry,← border_coeff]
    simp only [map_mul,border_C,border_y,map_pow,map_sub,border_x,mul_zero,map_one]
    norm_num [Polynomial.coeff_C_mul,← map_pow,← map_mul]
  next hi =>
    exact entry_x_pow_mul (by omega) _ _

def assignment (P Q : Plane K) (z : ℕ → K) (s : K) :=
  vectorAt (stretch s (edge 2 P)) (stretch s (edge 3 Q)) (stretch s z)

theorem Joint.leading (g : Joint P Q h J) (s : K) (z : ℕ → K) :
    OnFace (assignment P Q z s) (dilate s 1 1 P) 0 14 1 2 1 ∧
    OnFace (assignment P Q z s) (dilate s 1 1 Q) 16 21 1 2 1 := by
  constructor
  · refine ⟨g.left.low.dilate _ _ _,?_⟩
    intro i j hj
    rw [Nat.zero_add,assignment,read_p _ _ _ (by omega),stretch,edge,
      show 7*2-2*i=j by omega,entry_dilate]
    simp
  · refine ⟨g.right.low.dilate _ _ _,?_⟩
    intro i j hj
    rw [assignment,read_q _ _ _ (by omega),stretch,edge,
      show 7*3-2*i=j by omega,entry_dilate]
    simp

theorem Joint.frame (g : Joint P Q h J) (hz : IsDivision (edge 2 P) (edge 3 Q) z)
    (hs : s ≠ 0) : Frame (assignment P Q z s) := by
  obtain ⟨hp,hq⟩ := g.leading s z
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold system
    split
    · rename_i ht
      rw [pt,qt,hp.bracket hq (by omega),g.top s ht.1,ite_eq_right ht.2,mul_zero]
    split
    · rename_i ht
      exact (hz.stretch s).row ht.1 ht.2.2
    rfl
  · rw [assignment,read_p _ _ _ (by decide),stretch,g.left.edge_zero,pow_zero,one_mul]
  · change value _ (label (16+0)) = _
    rw [assignment,read_q _ _ _ (by decide),stretch,g.right.edge_zero,pow_zero,one_mul]
  · have he := hp.bracket hq (by decide : 2*17+1*1 ≤ 14+21) 8 12
    rw [g.top s (by decide),ite_eq_left ⟨rfl,rfl⟩,← pt,← qt,
      show localRow 8 12 pt qt 17 1 = [(label 7,label 26,1)] by decide +kernel] at he
    intro hh
    simp [rowValue,hh,hs,g.jn] at he

theorem Joint.normalize [CharZero K] (g : Joint P Q h J) :
    ∃ (s : K) (σ : ℕ → K), s ≠ 0 ∧ Frame σ ∧ value σ 263 = value σ 257 ∧
      (∀ i ≤ 7, value σ (label i) = s^i*edge 2 P i) ∧
      (∀ i ≤ 10, value σ (label (16+i)) = s^i*edge 3 Q i) := by
  let z := division (edge 2 P) (edge 3 Q)
  have hz : IsDivision (edge 2 P) (edge 3 Q) z := divide g.left.edge_zero _
  have h₀ := g.frame hz one_ne_zero
  have h₄ := h₀.fourth
  have h₅ := h₀.fifth
  have read (s : K) (i : ℕ) (hi : i ≤ 7) :
      value (assignment P Q z s) (label (32+i)) = s^i*z i :=
    read_z _ _ _ hi
  have h4 : z 4 ≠ 0 := by simpa only [read 1 4 (by decide),one_pow,one_mul] using
    (show value (assignment P Q z 1) (label (32+4)) ≠ 0 from h₄)
  have h5 : z 5 ≠ 0 := by simpa only [read 1 5 (by decide),one_pow,one_mul] using
    (show value (assignment P Q z 1) (label (32+5)) ≠ 0 from h₅)
  let s := z 4/z 5
  have hs := div_ne_zero h4 h5
  refine ⟨s,_,hs,g.frame hz hs,?_,fun _ hi => read_p _ _ _ hi,fun _ hi => read_q _ _ _ hi⟩
  change value (assignment P Q z s) (label (32+5)) = value (assignment P Q z s) (label (32+4))
  rw [read _ _ (by decide),read _ _ (by decide),pow_succ s 4,mul_assoc,show s*z 5=z 4
    from div_mul_cancel₀ _ h5]

end TwoSeven

end J2
