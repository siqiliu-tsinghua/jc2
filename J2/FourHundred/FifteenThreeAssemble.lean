module

public import J2.FourHundred.FifteenThreeFrame

/-! # The two bounded panels on the original path -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable {α β γ θ w e r : K[X]}

omit [CharZero K] [IsAlgClosed K] in
theorem panel (hp : Bound (dir 1 1) (translateY γ P) ↑(20*m:ℕ))
    (hd : Light.Deep 4 (20*m) (translateY β P)) (he : e.natDegree ≤ 1)
    (ha : α-γ = e+X^2*r) (hu : translateY α P = U)
    (ht : Bound (inward 5 4) U (-((↑(5:ℕ):ℤ)*↑(15*m:ℕ))))
    (hs : Bound (inward 7 5) U (-↑(99*m:ℕ)))
    (hi : Starts (focus 5 4 (15*m) U) (7*m))
    (ho : Bound (inward 11 5) (translateY w (focus 5 4 (15*m) U)) (-↑(22*m:ℕ))) :
    Panel (translateY (e+γ) P) m (β-(e+γ)) (w-liftShift (-r)) := by
  have h₁ : translateY (e+γ) P = translateY (X^2*(-r)) U := by
    rw [← hu,sum_shift,show X^2*(-r)+α = e+γ by linear_combination ha]
  refine ⟨by rw [← sum_shift]; exact ordinary_shift hp he,
    by rw [sum_shift,sub_add_cancel]; exact hd,?_,?_,?_,?_⟩
  · rw [h₁]; exact preserve ht (by decide) _
  · rw [h₁]; exact preserve hs (by decide) _
  · rw [h₁,move_focus ht]
    exact MvPolynomial.mem_support_iff.mp (hi.shift
      (by simp [liftShift,border_along] : border (y K+along (liftShift (-r))) = X)).mem
  rw [h₁,move_focus ht,sum_shift,sub_add_cancel]
  exact ho

theorem Fourth.arc (h : Fourth P Q U V f L) :
    ∃ w : K[X], w.eval 0 ≠ 0 ∧
      Bound (inward 11 5) (translateY w (innerP U)) (-66) ∧
      Bound (inward 11 5) (translateY w (innerQ V)) (-110) := by
  obtain ⟨b,hb,he⟩ := (Opposite.masses_mem L).mp (by simp [h.masses] : 2 ∈ Opposite.masses L)
  have hn : b ≠ 0 := by
    rintro rfl
    exact h.orbit.nz ((mem_roots h.orbit.ne).mp (Multiset.mem_toFinset.mp hb))
  obtain ⟨t,ht,ht'⟩ := h.orbit.realize b hn
  have hc := h.sheet.chart t (ht'.trans he) (by decide)
  obtain ⟨A,B,path,_,g⟩ := hc.forced (a:=11) (b:=5) (by decide +kernel) (by decide) rfl
  obtain ⟨w,hw,hp,hq⟩ := Axis.path_move path
  exact ⟨w,hw.trans_ne ht,by unfold innerP; rw [hp]; exact g.first,
    by unfold innerQ; rw [hq]; exact g.second⟩

theorem frame (h : Routed P Q H z 3 5 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩) :
    ∃ U V d w J, Frame (K:=K) U V d w J := by
  obtain ⟨A,B,f,t,J,D,M,⟨R,S,s⟩,g,hm,hc⟩ := setup h
  obtain ⟨U,V,F,L,u⟩ := g.fourth hm hc
  obtain ⟨γ,hγ,h₁,h₂⟩ := s.turn (g.forty_one u)
  obtain ⟨α,hα,hp,hq⟩ := Axis.path_move u.path
  obtain ⟨β,hβ,hl,hr⟩ := g.arc
  obtain ⟨e,r,he,ha⟩ := affine (α-γ)
  obtain ⟨w,hw,ho,ho'⟩ := u.arc
  have ht := u.sheet.chart 0 u.orbit.order_zero (by decide)
  simp [center] at ht
  have hi := u.centre_bound
  refine ⟨_,_,_,_,J,?_,?_,panel (m:=3) h₁ hl he ha hp u.tie.first hi.1 ht.first ho,
    panel (m:=5) h₂ hr he ha hq u.tie.second hi.2 ht.second ho',?_,g.jn⟩
  · have hu := congrArg (eval 0) ha
    simp [hα,hγ] at hu
    simp [hβ,hγ,← hu,g.nz]
  · simpa [liftShift] using hw
  · have hj : localJac 60 100 A B = MvPolynomial.C J*x K^157 := g.equation
    rw [translateY,localJac_subst_y,hj,map_mul,subst_C,map_pow,subst_x]
    simp [along_dy,y]


end J2.FourHundred.FifteenThree
