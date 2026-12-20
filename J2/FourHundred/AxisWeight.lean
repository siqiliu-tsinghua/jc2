module

public import J2.FourHundred.AxisGap
import J2.Residue.Regular

/-! # The fourth translation coefficient vanishes at the heavy point -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

structure WeightData (P Q G : Plane K) (z J : K) (p q : K[X]) : Prop extends Side P Q z J where
  low : p.eval 0 = 0
  high : q.eval 0 = z
  lightP : Bound (inward 10 1) (translateY p P) (-90)
  lightQ : Bound (inward 10 1) (translateY p Q) (-150)
  heavy : Tie (translateY q P) (translateY q Q) 3 5 7 21 5
  level : Level (dir 1 3) G 1
  unit : (border G).eval 0 ≠ 0
  deep : x K^21 ∣ zoom 21 5 (translateY q G)

theorem cut (q : K[X]) : ∃ w t : K[X], w.natDegree ≤ 3 ∧ q = w+X^4*t := by
  have hd := natDegree_modByMonic_lt q (monic_X_pow 4) (by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at this
    omega)
  rw [natDegree_X_pow] at hd
  exact ⟨_,_,Nat.le_of_lt_succ hd,(modByMonic_add_div q _).symm⟩

def line (w : K[X]) := y K-along w

theorem line_zoom {w t : K[X]} (he : q = w+X^4*t) :
    zoom 21 5 (translateY q (line w)) = x K^20*(x K*y K+zoom 21 5 (along t)) := by
  have h₁ : translateY q (line w) = y K+x K^4*along t := by
    simp [translateY,line,subst_along,he]
    ring
  rw [h₁,map_add,map_mul,map_pow]
  simp only [zoom,subst_x,subst_y]
  ring

theorem Side.weight [CharZero K] [IsAlgClosed K] (h : Side P Q z J) :
    ∃ G p q, WeightData P Q G z J p q := by
  obtain ⟨p,hp,h₁,h₂⟩ := h.axis
  obtain ⟨U,V,path,g,tie⟩ := h.terminal
  obtain ⟨q,hq,rfl,rfl⟩ := path_move path
  obtain ⟨w,t,hw,he⟩ := cut q
  have hl : Level (dir 1 3) (line w) 1 :=
    (bound_y K _).sub (along_degree hw _)
  obtain ⟨v,hv,hu⟩ := h.separate hp hq (m := 3) (n := 5) h.upperP h.upperQ h.first
    (by decide) hl (i := 67) (N := 512) (by decide) (by decide)
  have hz : v = 0 := earlier hv (n := 15) (a := 10) (b := 1) (d := 0)
    (by decide) (by decide) (by decide) h₁ h₂ (by simp) (by decide) (by decide)
  rw [hz,neg_zero] at hu
  have hw' : w.eval 0 = z := by simpa [he] using hq
  refine ⟨line w,p,q,h,hp,hq,h₁,h₂,tie,hl,by simp [line,border_along,hw',h.nz],?_⟩
  have hf : border (x K*y K+zoom 21 5 (along t)) = C (t.eval 0) := by
    rw [map_add,zoom_border (by decide) (by decide),border_along]
    simp
  have ht : t.eval 0 = 0 := by
    by_contra hn
    obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
    rw [h.far] at hF
    have hs := tie.endForm g path h.first h.second (h.centered z) hF (d := 3)
      rfl (by decide) rfl
    exact no_gap hs (by norm_num [h.jn]) (read hu (n := 35) (a := 21) (b := 5)
      (by decide) (by decide) (by decide) tie.first tie.second (line_zoom he)
      hf hn rfl (by decide) hs.da)
  obtain ⟨u,rfl⟩ := X_dvd_iff.mpr (show t.coeff 0 = 0 by rwa [coeff_zero_eq_eval_zero])
  rw [line_zoom he]
  refine ⟨y K+x K^4*zoom 21 5 (along u),?_⟩
  rw [map_mul along,map_mul (zoom 21 5)]
  simp only [along_X,zoom,subst_x]
  ring

end J2.FourHundred.Axis
