module

public import J2.GD.Flux.Apply
public import J2.Local.Diagonal
public import J2.OneTwentySix.Edge

/-!
# The two degree-147 branches with a common positive clock

Both have exterior degree three, defect two and height six. The two
possible top directions give a pair of width bounds for each polynomial.
-/

@[expose] public section
noncomputable section
namespace J2.OneFortySeven
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K} {J d : K}
  {r e : ℕ}

structure Region (r e : ℕ) (P : Plane K) : Prop where
  upper : Bound (dir 1 1) P (↑(e*6:ℕ))
  lower : Bound (inward (↑(7-r:ℕ)) 7) P (-(20*e:ℤ))

structure Frame (r : ℕ) (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  which : r = 2 ∨ r = 3
  fst : Region r r P
  snd : Region r 7 Q
  first : border P = f^r
  second : border Q = f^7
  degree : f.natDegree = 6
  root : f.rootMultiplicity 0 = r+2
  light : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1
  jn : J ≠ 0
  eqn : localJac (↑(r*3:ℕ)) 21 P Q = MvPolynomial.C J*x K^(r*3+19)

theorem Region.tilt (h : Region r e P) (b : K) : Region r e (J2.tilt b P) :=
  ⟨h.upper.tilt (by decide) b,h.lower.tilt (by simp) b⟩

theorem Region.dilate (h : Region r e P) (t u a : K) : Region r e (J2.dilate t u a P) :=
  ⟨h.upper.dilate _ _ _,h.lower.dilate _ _ _⟩

theorem Region.top (h : Region r e P) (hf : (border P).natDegree = e*6) (hn : border P ≠ 0) :
    Top (dir 1 1) P (↑(2*(e*3):ℕ)) ∧
    (faceCol (dir 1 1) (↑(2*(e*3):ℕ)) P).natDegree = 2*(e*3) := by
  have hv : idx 0 (e*6) ∈ P.support := by
    rw [MvPolynomial.mem_support_iff,← border_coeff,← hf]
    exact leadingCoeff_ne_zero.mpr hn
  rw [show 2*(e*3) = e*6 by omega]
  refine ⟨top_of_mem h.upper hv (by simp [wt_dir]),?_⟩
  have hb : Level (dir 1 1) P (e*6) := by simpa [Level] using h.upper
  simpa using hb.faceCol_degree hv (by decide) (by decide)

namespace Frame
variable (h : Frame r P Q f J)
include h

theorem pos : 0 < r := by have := h.which; omega

theorem nz : f ≠ 0 := fun h₀ => by have := h.degree; rw [h₀,natDegree_zero] at this; omega

theorem tilt (b : K) : Frame r (J2.tilt b P) (J2.tilt b Q) f J := by
  refine ⟨h.which,h.fst.tilt b,h.snd.tilt b,by rw [border_tilt,h.first],
    by rw [border_tilt,h.second],h.degree,h.root,h.light,h.jn,?_⟩
  rw [J2.tilt,localJac_subst_y,h.eqn]
  simp [shiftY,x,y]

theorem top : Top (dir 1 1) P (↑(2*(r*3):ℕ)) ∧
    (faceCol (dir 1 1) (↑(2*(r*3):ℕ)) P).natDegree = 2*(r*3) :=
  h.fst.top (by rw [h.first,natDegree_pow,h.degree]) (by rw [h.first]; exact pow_ne_zero _ h.nz)

theorem tall : Tall P (↑(r*3:ℕ)) 2 (f^r) := by
  have hx : 0 < r*(r+2) ∧ r*(r+2) < r*6 := by rcases h.which with rfl|rfl <;> decide
  have hr := h.pos
  have hn := pow_ne_zero r h.nz
  refine ⟨by omega,by decide,layer_border h.first hn _,?_,by rw [natDegree_pow,h.degree]; omega⟩
  apply not_full_of_order hn (z := 0)
  · rw [order_pow h.nz,h.root]; exact hx.1
  · rw [order_pow h.nz,h.root,natDegree_pow,h.degree]
    exact hx.2

variable [CharZero K] [IsAlgClosed K]

theorem outer : Blocks P (↑(r*3:ℕ)) (r*3) ∧ Guides P (↑(r*3:ℕ)) Q 21 21 ∧ Q ≠ 0 := by
  have hn := pow_ne_zero 7 h.nz
  obtain ⟨hg,ht⟩ := h.tall.outer (layer_border h.second hn 21) h.jn
    (by omega : (↑(r*3+19:ℕ):ℤ) = ↑(r*3:ℕ)+21-2) h.eqn
  refine ⟨?_,hg,fun hz => hn (by rw [← h.second,hz,map_zero])⟩
  intro w A hw hx ha hp z
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ht hw hx ha hp z
  apply Int.natCast_dvd_natCast.mp
  exact ⟨u-10*v,by linear_combination hu-10*hv⟩

theorem rims : ∃ U V d, Frame r U V f J ∧ Rim (r*3) U d ∧ Rim 21 V d := by
  obtain ⟨b,d,hb⟩ := two_rims (n := 21) (by have := h.pos; omega) (by decide) h.top.2
    (Q := Q) (fun b => ⟨(h.tilt b).top.1,(h.tilt b).outer⟩)
  exact ⟨_,_,d,h.tilt b,hb⟩

theorem primitive : ∃ U, coeffX P 1 = GD.correction r 3 f U ∧ U.natDegree ≤ 2 := by
  obtain ⟨U,hU⟩ := GD.single_primitive (a := 7-r) (b := 7) (s := 7) (D := 3)
    h.nz h.pos (by decide) (by rcases h.which with rfl|rfl <;> decide)
    (by decide) (by omega) h.first h.second h.jn h.eqn h.root h.light
    (by have := h.which; omega) (by
      have hb := h.fst.lower
      rcases h.which with rfl|rfl <;> exact hb)
  have hp : (coeffX P 1).natDegree < r*f.natDegree := by
    rw [h.degree]
    by_cases hz : coeffX P 1 = 0
    · rw [hz,natDegree_zero]; have := h.pos; omega
    have ht := leadingCoeff_ne_zero.mpr hz
    rw [leadingCoeff,coeffX_coeff] at ht
    have hh := h.fst.upper _ (MvPolynomial.mem_support_iff.mpr ht)
    rw [wt_dir,idx_left,idx_right] at hh
    omega
  have hd := GD.correction_degree h.nz h.pos hU hp
  rw [h.degree] at hd
  exact ⟨U,hU,by omega⟩

end Frame
end J2.OneFortySeven
