module

public import J2.TwoTen.Ten.Head
public import J2.TwoSeven.Affine

/-! # Removing the two translations and the free shear before reduction -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {s : ℕ} {e δ c a m J : K}

theorem Form.sub (h : Form s e δ a m P) (g : Form s e δ a m Q) :
    Form s e δ a m (P-Q) := by
  refine ⟨h.width.sub g.width,h.height.sub g.height,?_,?_⟩
  · rw [map_sub]; exact h.low.sub g.low
  rw [turnW,back,map_sub,map_sub,map_sub]
  exact h.high.sub g.high

theorem Form.pad (h : Form s e δ a m P) (k : ℕ) (b : K) :
    Form (k+s) e δ a m (C b*(x K^k*P)) := by
  have hx : Bound (axis 0) (x K) 1 := bound_x K _
  refine ⟨(((hx.pow k).mul h.width).C_mul _).mono (by omega),
    ((((x_bound K).pow k).mul h.height).C_mul _).mono (by omega),?_,?_⟩
  · rw [trim,map_mul,map_mul,map_pow,subst_C,subst_x]
    apply ((((bound_x K _).pow k).mul h.low).C_mul b).mono
    rw [inward_zero]; omega
  have hx' : reindex (axis 0) 1 1 (x K) = 1 := by
    rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
    simp [wt_axis]
  have hh : Bound (axis 1) (back s P) ↑(2*s) := reindex_y _ h.height
  have hr : back (k+s) (C b*(x K^k*P)) = C b * back s P := by
    rw [back,reindex_C_mul,show (↑(k+s):ℤ) = k*1+s by omega,
      (hx.pow k).reindex_mul h.width,hx.reindex_pow,hx',one_pow,one_mul]
    rfl
  rw [turnW,hr,cross,reindex_C_mul,hh.reindex_raise (by omega),
    slide,map_mul,map_mul,map_pow,subst_C,subst_x]
  apply ((((bound_x K _).pow _).mul h.high).C_mul b).mono
  rw [inward_zero]; omega

theorem constant_form (e δ a m : K) : Form 0 e δ a m (1:Plane K) := by
  have ht : turnW 0 (1:Plane K) = 1 := by
    rw [turnW,back,cross,← map_one (C : K →+* Plane K),reindex_C]
    simp only [Nat.cast_zero,Int.toNat_zero,pow_zero,mul_one,mul_zero,reindex_C]
  refine ⟨unit_bound _ _,unit_bound _ _,?_,?_⟩
  · rw [map_one,Nat.cast_zero,neg_zero]; exact unit_bound _ _
  rw [ht,map_one,mul_zero,Nat.cast_zero,neg_zero]; exact unit_bound _ _

theorem Form.cleaned (h : Form s e δ a m P) : Form s e δ a m (TwoSeven.trim s P) := by
  have hg := (constant_form e δ a m).pad s (entry P s 0)
  rw [mul_one,add_zero] at hg
  exact h.sub hg

def shear (P Q : Plane K) := Q-C (entry Q 2 6)*(x K^2*P)

structure Fixed (P Q : Plane K) : Prop where
  first : entry P 3 0 = 0
  second : entry Q 5 0 = 0
  elim : entry Q 2 6 = 0

theorem Monic.fix (h : Monic P Q J e δ c a m) :
    ∃ U V, Monic U V J e δ c a m ∧ Fixed U V ∧
      (∀ j, entry U 0 j = entry P 0 j) ∧ (∀ j, entry V 0 j = entry Q 0 j) := by
  have hs := h.right.sub (h.left.pad 2 (entry Q 2 6))
  have hv : localJac 3 5 P (shear P Q) = localJac 3 5 P Q := by
    have hx : localJac 3 5 P (x K^2*P) = 0 := by
      simp [localJac,radial,x]
      ring
    rw [shear,localJac_sub,localJac_C_mul,hx,mul_zero,sub_zero]
  have hp (j : ℕ) : entry (TwoSeven.trim 3 P) 0 j = entry P 0 j := by
    simp [TwoSeven.trim,entry_sub,entry_scale,entry_x]
  have hq (j : ℕ) : entry (TwoSeven.trim 5 (shear P Q)) 0 j = entry Q 0 j := by
    rw [TwoSeven.trim,entry_sub,entry_scale,entry_x,ite_eq_right (by omega),mul_zero,sub_zero,
      shear,entry_sub,entry_scale,entry_x_pow_mul (by decide),mul_zero,sub_zero]
  refine ⟨TwoSeven.trim 3 P,TwoSeven.trim 5 (shear P Q),⟨⟨h.left.cleaned,hs.cleaned,?_⟩,
    (hp _).trans h.p,(hq _).trans h.q⟩,⟨TwoSeven.trim_zero ..,TwoSeven.trim_zero ..,?_⟩,hp,hq⟩
  · rw [← h.eqn,← hv]
    simp [TwoSeven.trim,localJac,radial,x]
    ring
  rw [TwoSeven.trim,entry_sub,entry_scale,entry_x,ite_eq_right (by decide),mul_zero,sub_zero,
    shear,entry_sub,entry_scale,show entry (x K^2*P) 2 6 = entry P 0 6 from entry_pad P 0 6 2,h.p,mul_one,sub_self]

end J2.TwoTen.Ten
