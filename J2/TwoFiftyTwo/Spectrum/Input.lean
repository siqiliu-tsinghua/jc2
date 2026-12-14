module

public import J2.OneFortySeven.Input
public import J2.Poles.Five
public import J2.Approx.Rim

/-! # Both reverse directions at the fivefold branch of depth seven twelfths -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H U V : Plane K} {r m : ℕ}
    {z β c d J : K}

def raw (m : ℕ) (β : K) (P : Plane K) :=
  centerFace (mixed 3 1) (↑m) 1 β P

def moved (m : ℕ) (β c : K) (P : Plane K) := tilt c (raw m β P)

structure Side (P : Plane K) (r : ℕ) (β c d : K) : Prop where
  pos : Bound (mixed 3 1) P (↑(r*3:ℕ))
  low : Bound (inward 7 12) (moved (r*3) β c P) (-(35*r:ℤ))
  total : Bound (dir 1 1) (moved (r*3) β c P) (↑(2*(r*3):ℕ))
  rims : Rim (r*3) (moved (r*3) β c P) d

structure Frame (P Q : Plane K) : Prop where
  chart : Chart P Q 5 12 3 2 5
  degree : (border P).natDegree = 30
  bound : Bound (dir 1 1) P 30

namespace Frame

variable (h : Frame P Q)
include h

theorem tilted (c : K) : Frame (tilt c P) (tilt c Q) := by
  refine ⟨h.chart.shift (V := shiftY 1 c) ?_ ?_,by rw [border_tilt,h.degree],
    h.bound.tilt (by decide) _⟩ <;> simp [shiftY,x,y]

theorem top :
    Top (dir 1 1) P (↑(2*15:ℕ)) ∧
    (faceCol (dir 1 1) (↑(2*15:ℕ)) P).natDegree = 2*15 := by
  have hv : idx 0 (2*15) ∈ P.support := by
    rw [MvPolynomial.mem_support_iff,← border_coeff,show 2*15 = 30 by rfl,← h.degree]
    exact leadingCoeff_ne_zero.mpr h.chart.first.ne
  refine ⟨top_of_mem h.bound hv (by simp [wt_dir]),?_⟩
  have hb : Level (dir 1 1) P (2*15) := by simpa [Level] using h.bound
  simpa using hb.faceCol_degree hv (by decide) (by decide)

theorem tall : Tall P 15 2 (border P) := by
  have hz : (border P).rootMultiplicity 0 = 25 := by
    rw [row_order_zero]; exact h.chart.first.ord
  exact ⟨by decide,by decide,layer_border rfl h.chart.first.ne _,
    not_full_of_order h.chart.first.ne (by rw [hz]; decide) (by rw [hz,h.degree]; decide),
    by rw [h.degree]; decide⟩

variable [CharZero K] [IsAlgClosed K]

theorem outer : Blocks P 15 15 ∧ Guides P 15 Q 36 36 ∧ Q ≠ 0 := by
  obtain ⟨j,hj,he⟩ := h.chart.equation
  obtain ⟨hg,ht⟩ := h.tall.outer (layer_border rfl h.chart.second.ne 36) hj
    (by decide : (↑((5+12)*3-2:ℕ):ℤ) = 15+36-2) he
  refine ⟨?_,hg,h.chart.second.nonzero⟩
  intro w A hw hx ha hp z
  obtain ⟨_,⟨v,hv⟩⟩ := ht hw hx ha hp z
  apply Int.natCast_dvd_natCast.mp
  norm_num at hv ⊢
  omega

theorem rims : ∃ c d : K, Rim 15 (tilt c P) d ∧ Rim 36 (tilt c Q) d :=
  two_rims (by decide) (by decide) h.top.2
    (Q := Q) (fun b => ⟨(h.tilted b).top.1,(h.tilted b).outer⟩)

end Frame

theorem input [CharZero K] [IsAlgClosed K]
    (g : Routed P Q H z 5 12 15 6 15 6 3 1 3 2 5 ⟨15,3,[]⟩) :
    ∃ (U V : Plane K) (β c d : K), β ≠ 0 ∧ Keller U V ∧
      Side U 5 β c d ∧ Side V 12 β c d ∧ Starts (moved 15 β c U) 25 := by
  obtain ⟨a,hp,hq⟩ := OneFortySeven.reverse_bound g
  have b := Opposite.shift_branch g.toBranch a
  have hu := OneFortySeven.chart_bound b.leading_left.bound hp (z^3)
  have hv := OneFortySeven.chart_bound b.leading_right.bound hq (z^3)
  have hc := b.col_chart
  obtain ⟨_,_,s,_,tie⟩ := hc.forced (by decide +kernel) (by decide : Nat.Coprime 7 12) rfl
  obtain ⟨rfl,rfl⟩ := s.trivial hc (by decide)
  have hf : Frame (raw 15 (z^3) (Opposite.shift a P)) (raw 36 (z^3) (Opposite.shift a Q)) := by
    refine ⟨hc,?_,hu⟩
    obtain ⟨u,v,hn,_,he,_⟩ := b.powers
    erw [raw,centerFace_border b.leading_left.bound he,natDegree_C_mul hn,natDegree_pow,
      natDegree_comp,b.col_degree,natDegree_X_add_C]
  obtain ⟨c,d,h₁,h₂⟩ := hf.rims
  exact ⟨_,_,_,c,d,pow_ne_zero 3 b.root_ne,b.minimal.keller,
    ⟨b.leading_left.bound,tie.first.tilt (by decide) c,hu.tilt (by decide) c,h₁⟩,
    ⟨b.leading_right.bound,tie.second.tilt (by decide) c,hv.tilt (by decide) c,h₂⟩,
    (hf.tilted c).chart.first⟩

end J2.TwoFiftyTwo.Spectrum
