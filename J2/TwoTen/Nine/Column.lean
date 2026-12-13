module

public import J2.TwoTen.Nine.Sixth
public import J2.Cover.Single
public import J2.Poles.EqualityCap
public import J2.Residue.Multiplier

/-! # Two moments on the same angle in degree (140,210) -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Nine
open Residue Poles MvPolynomial

variable {K : Type*} [Field K] {P Q H R : Plane K} {f : Polynomial K} {J z : K}

def square (z a : K) := (y K-C z-C a*x K)^2

theorem square_bound (z a : K) : Bound (dir 1 1) (square z a) (↑(2:ℕ)) := by
  have hl : Bound (dir 1 1) (y K-C z-C a*x K) 1 :=
    ((bound_y _ _).sub ((bound_C _ _).mono (by decide))).sub ((bound_x _ _).C_mul _)
  simpa only [square,mul_one] using hl.pow 2

theorem test_square (z a : K) (T : Plane K) :
    ∃ W, test 3 2 z a T (square z a) = x K^6*W ∧ border W = Polynomial.X^2 := by
  refine ⟨(y K+x K*T)^2,?_,by simp⟩
  simp only [test,square,map_pow,map_mul,map_sub,subst_y,subst_x,subst_C]
  ring

variable [CharZero K] [IsAlgClosed K]
    (h : Data 2 3 14 4 14 6 P Q R f J)
    (hn : z ≠ 0) (hz : f.rootMultiplicity z = 9) (h₀ : 0 < f.rootMultiplicity 0)
    (hl : ∀ a : K, a ≠ z → f.rootMultiplicity a ≤ 3)
include h hn hz h₀ hl

theorem plain : Value (center z P) (center z Q) 18 120 15 (entry R 15 27) :=
  h.isolate_below hz hn (by decide) h₀ hl (by decide) (by intro j hj h₃; constructor <;> omega)

theorem residue : entry R 15 27 ≠ 0 := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  obtain ⟨A,B,T,form,hT,ht,hd⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 3) (b := 2) (d := 1) (by decide +kernel)
    (by decide) rfl rfl (by decide) rfl (by decide) hF (plain h hn hz h₀ hl)
  intro he
  exact fifth form (by norm_num [h.jn]) hT hd (by rw [ht,he,zero_mul])

theorem weighted (hp : Level (dir 1 1) P 28) (hq : Level (dir 1 1) Q 42) (a : K) :
    Value (center z P) (center z (square z a*Q)) 18 120 18 0 := by
  obtain ⟨W,hw,he⟩ := Data.diagonal_test h.table.monic (by decide) hp hq
    (square_bound z a) (N := 120) (i := 18) (by decide)
  rw [← he]
  exact h.isolate_multiple hw hz hn (by decide) h₀ hl (by decide)
    (by intro j hj h₃; constructor <;> omega)

theorem diagonal (hp : Level (dir 1 1) P 28) (hq : Level (dir 1 1) Q 42) : False := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (a := 3) (b := 2)
    (by decide +kernel) (by decide) rfl
  obtain ⟨a,T,hw⟩ := path.carry
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have hf := t.endForm h' path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  obtain ⟨L,hd,_,hdiv⟩ := ((plain h hn hz h₀ hl).shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second (by decide) (by decide) hf.da
  obtain ⟨W,hW,hb⟩ := test_square z a (zoom 3 2 T)
  obtain ⟨M,hd',hr,hdiv'⟩ := hw.leading (weighted h hn hz h₀ hl hp hq a)
    (by decide) t.ap t.bp t.first t.second hW (by decide) (by decide) hf.da
  rw [hb] at hdiv'
  exact sixth hf (by norm_num [h.jn]) hd hdiv hd' hdiv' (by rw [hr,zero_mul])

theorem column : False := by
  obtain ⟨U,V,W,g,hp,hq⟩ := h.equality_cap (by decide) (by decide) (z := z)
    (by omega) (by omega) (i := 15) rfl (residue h hn hz h₀ hl)
  exact diagonal g hn hz h₀ hl hp hq

omit h hn hz h₀ hl in
theorem exclude (g : Branch P Q H z 70 2 3 56 14 5 1 14 4 9) : False := by
  obtain ⟨U,V,W,J,h,_,_⟩ := Cover.full g (γ := 6) rfl rfl
  obtain ⟨hz,hl⟩ := Cover.single g (l := 3) (by decide) (by
    rw [show (Sieve.Edge.mk 56 14 5 1 14 4 9).corners 2 3 =
      [(1,[9,1,1]),(1,[9,2])] by decide +kernel]
    simp)
  exact column h (pow_ne_zero _ g.root_ne) hz (Cover.positive_zero g).1 hl

end J2.TwoTen.Nine
