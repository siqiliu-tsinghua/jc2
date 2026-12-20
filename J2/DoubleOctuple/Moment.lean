module

public import J2.DoubleOctuple.Site
public import J2.Residue.Reverse
public import J2.Residue.Linear

/-! # The first two moments of the two elevenfold centres -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue Poles CommonRow Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

def Moment (P Q : Plane K) (f : K[X]) : Prop :=
  ∃ R, Low R 44 ∧ P ∣ Q-R ∧ slice R 43 = f

omit [CharZero K] [IsAlgClosed K] in
theorem Moment.along_mul (h : Moment P Q f) (A : K[X]) :
    Moment P (along A*Q) (A*f) := by
  obtain ⟨R,hR,hr,rfl⟩ := h
  refine ⟨along A*R,((along_bound A).mul hR).mono (by omega),?_,slice_along_mul ..⟩
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right hr _

omit [CharZero K] [IsAlgClosed K] in
theorem Moment.add (h : Moment P Q f) (g : Moment P G A) :
    Moment P (Q+G) (f+A) := by
  obtain ⟨R,hR,hr,rfl⟩ := h
  obtain ⟨S,hS,hs,rfl⟩ := g
  exact ⟨R+S,hR.add hS,by rw [add_sub_add_comm]; exact dvd_add hr hs,slice_add ..⟩

namespace Scene

variable (h : Scene P Q f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem monicY : MonicY P 44 := by
  have hp : Bound (dir 1 2) P ((44:ℕ)*(2:ℤ)) := h.low
  refine ⟨hp.axis_of_level (by decide),?_⟩
  have hd : (border P).natDegree = 44 := by rw [h.first,natDegree_pow,h.degree]
  have hm : (border P).Monic := by rw [h.first]; exact h.monic.pow _
  rw [hp.slice_corner,← hd,hm.coeff_natDegree,map_one]

omit [CharZero K] [IsAlgClosed K] in
theorem moment (j : ℕ) :
    ∃ A, Moment P (y K^j*Q) A ∧ A.natDegree ≤ 46+2*j := by
  have hu : Bound (dir 1 2) (y K^j*Q) (↑(j+66:ℕ)*↑(2:ℕ)) := by
    apply (((bound_y K (dir 1 2)).pow j).mul h.high).mono
    rw [dir_one]
    omega
  obtain ⟨R,t⟩ := table h.monicY (by decide) (by decide : 0 < 2) h.low hu
  obtain ⟨L,_,he⟩ := t.div
  exact ⟨_,⟨R,t.low,⟨L,by rw [he,add_sub_cancel_right]⟩,rfl⟩,
    t.numerator.slice_degree (by omega)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem pair (hm : Moment P G A) (hi : i < 512) :
    ∃ u v, Value (center 0 P) (center 0 G) 22 512 i u ∧
      Value (center z P) (center z G) 22 512 i v ∧ A.coeff i = u+v := by
  obtain ⟨R,hR,hr,rfl⟩ := hm
  have ht : AtIndex P G (22+22) 512 i ((slice R 43).coeff i) :=
    ⟨_,_,whole h.monicY hR hr _,(slice_coeff ..).symm⟩
  apply ht.split (by decide) (by decide) hi one_ne_zero h.apart.symm
  rw [h.first,two_roots h.monic h.apart h.degree h.inner h.outer,map_one,one_mul,map_zero,
    sub_zero,mul_pow,← pow_mul,← pow_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem zero (ha : Site P Q 0 A) (hb : Site P Q z B) (hm : Moment P (G*Q) L)
    (hi : i < 48) : L.coeff i = 0 := by
  obtain ⟨u,v,hu,hv,he⟩ := h.pair hm (by omega : i < 512)
  rw [he,ha.early hi hu,hb.early hi hv,add_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem constant (ha : Site P Q 0 A) (hb : Site P Q z B) : Moment P Q 0 := by
  obtain ⟨M,hm,hh⟩ := h.moment 0
  have he : M = 0 := by
    ext i
    rw [coeff_zero]
    rcases lt_or_ge i 48 with hi|hi
    · exact h.zero ha hb hm hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  simpa only [he,pow_zero,one_mul] using hm

end Scene

omit [CharZero K] [IsAlgClosed K] in
theorem Site.linear (h : Site P Q a A)
    (hv : Value (center a P) (center a (y K*Q)) 22 512 48 v)
    (hu : Value (center a P) (center a Q) 22 512 48 w)
    (he : ∀ M : K[X], ∃ u, Value (center a P) (center a (along M*Q)) 22 512 47 u) :
    v = a*w := by
  obtain ⟨M,hM⟩ := X_dvd_iff.mpr (show (C a-A).coeff 0 = 0 by simp [coeff_zero_eq_eval_zero,h.root])
  obtain ⟨u,hm⟩ := he M
  have hz := h.early (by decide) hm
  have h₁ := hu.pad (-a) 0
  have h₂ := hm.pad 1 1
  have h₃ := (hv.add h₁).add h₂
  have ht : center a (moveY A*1*Q) = center a (y K*Q)+
      MvPolynomial.C (-a)*(x K^0*center a Q)+MvPolynomial.C 1*(x K^1*center a (along M*Q)) := by
    rw [show A = C a-X*M by linear_combination -hM]
    simp [moveY,center,subst_along]
    ring
  rw [← ht] at h₃
  have hf := h.test (by decide) h₃
  rw [hz,mul_zero,add_zero,neg_mul,← sub_eq_add_neg] at hf
  exact sub_eq_zero.mp hf

namespace Scene

variable (h : Scene P Q f J z)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem first_moment (ha : Site P Q 0 A) (hb : Site P Q z B) :
    ∃ v : K, v ≠ 0 ∧ Moment P (y K*Q) (C v*X^48) := by
  obtain ⟨M,hm,hh⟩ := h.moment 1
  rw [pow_one] at hm
  have he : M = C (M.coeff 48)*X^48 := by
    ext i
    rw [coeff_C_mul_X_pow]
    split_ifs with ht
    · subst i; rfl
    rcases lt_or_gt_of_ne ht with hi|hi
    · exact h.zero ha hb hm hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨M.coeff 48,?_,he ▸ hm⟩
  have ht := h.constant ha hb
  obtain ⟨u,v,hu,hv,_⟩ := h.pair ht (by decide : 48 < 512)
  obtain ⟨r,s,hr,hs,hr'⟩ := h.pair hm (by decide : 48 < 512)
  have h₁ := ha.linear hr hu (by
    intro L
    obtain ⟨x,_,hx,_⟩ := h.pair (ht.along_mul L) (by decide : 47 < 512)
    exact ⟨_,hx⟩)
  have h₂ := hb.linear hs hv (by
    intro L
    obtain ⟨_,x,_,hx,_⟩ := h.pair (ht.along_mul L) (by decide : 47 < 512)
    exact ⟨_,hx⟩)
  rw [hr',h₁,h₂,zero_mul,zero_add]
  exact mul_ne_zero h.apart (fun he => hb.leading (he ▸ hv))

omit [CharZero K] [IsAlgClosed K] in
theorem balance (ha : Site P Q 0 A) (hb : Site P Q z B) (hi : 3 ≤ i) (hj : i ≤ 4) :
    (A+B).coeff i = 0 := by
  obtain ⟨M,hm,hh⟩ := h.moment 2
  obtain ⟨v,hv,hw⟩ := h.first_moment ha hb
  have ht := (hm.add (hw.along_mul (-(A+B)))).add ((h.constant ha hb).along_mul (A*B))
  have he : y K^2*Q+along (-(A+B))*(y K*Q)+along (A*B)*Q = moveY A*moveY B*Q := by
    simp only [moveY,map_neg,map_add,map_mul]
    ring
  rw [he,mul_zero,add_zero] at ht
  obtain ⟨u,w,hu,hw',he'⟩ := h.pair ht (by omega : i+48 < 512)
  rw [mul_comm (moveY A)] at hw'
  rw [ha.test (by omega) hu,hb.test (by omega) hw',zero_add,coeff_add,
    coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < i+48),zero_add,
    ← mul_assoc,coeff_mul_X_pow,coeff_mul_C,coeff_neg] at he'
  exact neg_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hv)

end Scene

end J2.DoubleOctuple
