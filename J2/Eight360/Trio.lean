module

public import J2.Eight360.Carry
public import J2.Eight360.Box
public import J2.ExtraOctuple.Mother
public import J2.TripleClock.Finish

/-! # Two low moments on the inner triple cannot both vanish -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Octuple TripleClock
variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : K[X]} {J z w u a b : K}
    {h i j k l m n d : ℕ} {M L : ℕ → K[X]}
variable {α β c v : K} {B R : Plane K}
variable [CharZero K] [IsAlgClosed K]

namespace Inner
open ExtraOctuple (monic deg count)
private theorem factors (t : Face 2 3 3 2 27 P Q f J) (s : Trio f z w u) :
    ∃ L R : K[X], f = ExtraOctuple.three z w u ^ 8*L ∧ L.Monic ∧ L.natDegree = 3 ∧
      (∀ x ∈ [z,w,u], L.eval x ≠ 0) ∧ R.natDegree = 12 ∧
      Eightfold.Mother.clockOp (ExtraOctuple.three z w u) L R = 1 := by
  classical
  have hd := s.distinct
  simp at hd
  have ht (x) (hx : x ∈ [z,w,u]) : (ExtraOctuple.three z w u).rootMultiplicity x = 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [count,hd,Ne.symm hd.2.1.1,Ne.symm hd.2.1.2,Ne.symm hd.2.2]
  have hm := (monic z w u).pow 8
  have hdiv : ExtraOctuple.three z w u ^ 8 ∣ f := by
    apply GD.dvd_of_orders hm.ne_zero
    intro x
    rw [order_pow (monic z w u).ne_zero]
    by_cases hx : x ∈ [z,w,u]
    · rw [ht x hx,s.high x hx]
    simp at hx
    simp [count,hx]
  obtain ⟨L,hL⟩ := hdiv
  have hmn := t.monic
  have hdeg := t.degree
  rw [hL] at hmn hdeg
  have hl := hm.of_mul_monic_left hmn
  rw [hm.natDegree_mul hl,natDegree_pow,deg] at hdeg
  have he (x) : f.rootMultiplicity x =
      8*(ExtraOctuple.three z w u).rootMultiplicity x+L.rootMultiplicity x := by
    rw [hL,rootMultiplicity_mul hmn.ne_zero,order_pow (monic z w u).ne_zero]
  have h₁ (x) (hx : x ∈ [z,w,u]) : L.rootMultiplicity x = 0 := by
    have hu := he x
    rw [s.high x hx,ht x hx] at hu
    omega
  obtain ⟨S,hs⟩ := t.clock
  rw [hL] at hs
  obtain ⟨R,hR,hr⟩ := residual hs (monic z w u) (deg z w u) hl (by omega) (by
    intro x
    rw [← hL]
    by_cases hx : x ∈ [z,w,u]
    · exact (s.high x hx).le
    exact (s.low x hx).trans (by decide)) (by
    intro x
    by_cases hx : x ∈ [z,w,u]
    · rw [h₁ x hx]; decide
    have := s.low x hx
    rw [he] at this
    omega)
  exact ⟨L,R,hL,hl,by omega,fun x hx h => (h₁ x hx).not_gt
    ((rootMultiplicity_pos hl.ne_zero).mpr h),hR,hr⟩

private theorem amplitude {L : K[X]} (t : Face 2 3 3 2 27 P Q f J) (hz : f.rootMultiplicity z = 8)
    (hf : f = ExtraOctuple.three z w u ^ 8*L) (hw : z ≠ w) (hu : z ≠ u) (hl : L.eval z ≠ 0) :
    ∃ a k, a ≠ 0 ∧ Signal P Q z a ∧ label k ∧
      256*(3*J)^3 = 13^3*k*(((z-w)*(z-u))^8*L.eval z)^2*a^13 := by
  let F := ((X-C w)*(X-C u))^8*L
  have hh : f = (X-C z)^8*F := by
    rw [hf,ExtraOctuple.three,mul_assoc (X-C z),mul_pow,mul_assoc]
  have he : F.eval z = ((z-w)*(z-u))^8*L.eval z := by simp [F]
  obtain ⟨a,ha,hs,k,hk,hv⟩ := signal_law t hz hh
    (by
      rw [he]
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hw) (sub_ne_zero.mpr hu))) hl)
  exact ⟨a,k,ha,hs,hk,he ▸ hv⟩

theorem voices (t : Face 2 3 3 2 27 P Q f J) (s : Trio f z w u) :
    ∃ a b c, Signal P Q z a ∧ Signal P Q w b ∧ Signal P Q u c ∧
      (a+b+c ≠ 0 ∨ z*a+w*b+u*c ≠ 0) := by
  obtain ⟨L,R,hf,hl,dl,hv,dr,he⟩ := factors t s
  have hn := s.distinct
  simp at hn
  have h₁ : z ≠ w := hn.2.1.1
  have h₂ : z ≠ u := hn.2.1.2
  have h₃ : w ≠ u := hn.2.2
  obtain ⟨a,k,ha,sa,hk,ek⟩ := amplitude t (s.high z (by simp)) hf h₁ h₂ (hv _ (by simp))
  have hf' : f = ExtraOctuple.three w u z ^ 8*L := by
    rw [hf,ExtraOctuple.three,ExtraOctuple.three]
    congr 2
    ring
  have hf'' : f = ExtraOctuple.three u z w ^ 8*L := by
    rw [hf,ExtraOctuple.three,ExtraOctuple.three]
    congr 2
    ring
  obtain ⟨b,l,hb,sb,hl',el⟩ := amplitude t (s.high w (by simp)) hf' h₃ h₁.symm (hv _ (by simp))
  obtain ⟨c,j,_,sc,hj,ej⟩ := amplitude t (s.high u (by simp)) hf'' h₂.symm h₃.symm (hv _ (by simp))
  refine ⟨a,b,c,sa,sb,sc,?_⟩
  by_contra! hh
  obtain ⟨h,h'⟩ := hh
  have hp := linked h₁ h₂ ha h h' ek el
  have ht := linked h₃ h₁.symm hb (q := c) (r := a) (by linear_combination h)
    (by linear_combination h') el ej
  obtain ⟨_,_,_,_,_,_,_,hn,hm⟩ := assemble he hl dl dr h₁ h₃ h₂.symm hk hl' hj hp ht
  exact hm.impossible hn


end Inner

theorem Relay.triple (t : Relay P Q f J α β) (s : Trio f z w u) : False := by
  obtain ⟨U,V,h,h₁,h₂⟩ := t.inside (Reach.joint (t.reach s) t.inner s (Inner.voices t.inner s))
  exact Octuple.exclude_box h s h₁ h₂

end J2.Eight360
