module

public import J2.Orbit360.AxisBounds

/-! # Even and odd parts of lower terms in the implicit equation -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

namespace Quint
variable {K : Type*} [Field K] {p q r u w v f g l h P Q R S T : K[X]}
    {a b c d e t z : K} {n m i j k s : ℕ}

variable {D E F G H I L M N : K[X]}

/-- The odd linearization commutes with the derivative, up to a
multiple of the mismatch between the two tangents. -/
def View (D E F : K[X]) (n : ℕ) (p q : K[X]) : Prop :=
  ∃ f g h l r : K[X], Cap n 0 f ∧ Cap n 5 g ∧ Cap n 10 h ∧ Cap n 10 l ∧ Cap n 15 r ∧
    p = f+g+l+r ∧ q = f-g+l-r ∧ D*derivative f-E*g = F*h

namespace View

theorem le (hp : View D E F n p q) (ht : n ≤ m) : View D E F m p q := by
  obtain ⟨f,g,h,l,r,hf,hg,hh,hl,hr,hp'⟩ := hp
  exact ⟨f,g,h,l,r,hf.le ht le_rfl,hg.le ht le_rfl,hh.le ht le_rfl,
    hl.le ht le_rfl,hr.le ht le_rfl,hp'⟩

theorem const (z : K) : View D E F 0 (C z) (C z) :=
  ⟨C z,0,0,0,0,Cap.low (by simp),Cap.zero,Cap.zero,Cap.zero,Cap.zero,by simp⟩

theorem add (x : View D E F n p q) (y : View D E F n P Q) :
    View D E F n (p+P) (q+Q) := by
  obtain ⟨f,g,h,l,r,hf,hg,hh,hl,hr,rfl,rfl,h₁⟩ := x
  obtain ⟨G,H,I,L,M,hG,hH,hI,hL,hM,rfl,rfl,h₂⟩ := y
  refine ⟨f+G,g+H,h+I,l+L,r+M,hf.add hG,hg.add hH,hh.add hI,hl.add hL,hr.add hM,
    by ring,by ring,?_⟩
  rw [map_add]
  linear_combination h₁ + h₂

theorem mul (x : View D E F n p q) (y : View D E F m P Q) :
    View D E F (n+m) (p*P) (q*Q) := by
  obtain ⟨f,g,h,l,r,hf,hg,hh,hl,hr,rfl,rfl,h₁⟩ := x
  obtain ⟨G,H,I,L,M,hG,hH,hI,hL,hM,rfl,rfl,h₂⟩ := y
  have hk := hg.add (hr.le le_rfl (by decide : 5 ≤ 15))
  have hK := hH.add (hM.le le_rfl (by decide : 5 ≤ 15))
  refine ⟨f*G,f*H+g*G,f*I+h*G,f*L+l*G+l*L+(g+r)*(H+M),f*M+r*G+l*(H+M)+(g+r)*L,
    hf.mul hG,(hf.mul hH).add (hg.mul hG),(hf.mul hI).add (hh.mul hG),
    (((hf.mul hL).add (hl.mul hG)).add ((hl.mul hL).le le_rfl (by decide))).add (hk.mul hK),
    (((hf.mul hM).add (hr.mul hG)).add (hl.mul hK)).add (hk.mul hL),
    by ring,by ring,?_⟩
  rw [derivative_mul]
  linear_combination G*h₁+f*h₂

theorem pow (x : View D E F n p q) (i : ℕ) : View D E F (n*i) (p^i) (q^i) := by
  induction i with
  | zero => simpa using (const (D := D) (E := E) (F := F) (1:K))
  | succ i ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.mul x

theorem first (hd : u.natDegree ≤ 6) (d : K) (F : K[X]) :
    View (X*C d) (derivative u) F 6 (u+X*C d) (u-X*C d) := by
  refine ⟨u,X*C d,0,0,0,Cap.low hd,Cap.low ?_,Cap.zero,Cap.zero,Cap.zero,by ring,by ring,by rw [mul_comm,sub_self,mul_zero]⟩
  have hh := natDegree_mul_le (p := X) (q := C d)
  rw [natDegree_X,natDegree_C] at hh
  omega

theorem second (hw : w.natDegree ≤ 10) (hv : v.natDegree ≤ 4) (d : K) (u : K[X]) :
    View (X*C d) (derivative u) (X*(C d*derivative w-derivative u*v)) 10
      (w+X*v) (w-X*v) := by
  refine ⟨w,X*v,1,0,0,Cap.low hw,Cap.low ?_,Cap.low (by simp),Cap.zero,Cap.zero,
    by ring,by ring,by ring⟩
  have hh := natDegree_mul_le (p := X) (q := v)
  rw [natDegree_X] at hh
  omega

end View

theorem Near.correction (x : Near p q r) (hp : View D E F 6 p P)
    (hq : View D E F 10 q Q) (hP : p.comp (-X) = P) (hQ : q.comp (-X) = Q) :
    View D E F 28 (q^3-p^5-r) (Q^3-P^5-r.comp (-X)) := by
  induction x with
  | base =>
    simpa [sub_comp,pow_comp,hP,hQ] using
      (View.const (D := D) (E := E) (F := F) (0:K)).le (by decide : 0 ≤ 28)
  | @sub r i j x hn z ih =>
    have hl := ih.add (((View.const z).mul ((hp.pow i).mul (hq.pow j))).le
      (by simpa using hn))
    rw [sub_comp,mul_comp,C_comp,mul_comp,pow_comp,pow_comp,hP,hQ]
    convert hl using 1 <;> ring

end Quint

end J2.Orbit360
