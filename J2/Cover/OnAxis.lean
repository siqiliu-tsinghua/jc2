module

public import J2.TwoRoots.Eval
public import J2.Residue.Basic

/-! # Polynomial values of rational functions along the axis -/

@[expose] public section
noncomputable section
namespace J2.Cover
open MvPolynomial TwoRoots Residue

variable {K : Type*} [Field K] {f g : RatPlane K} {u v : Polynomial K} {P : Plane K}
    {n : ℕ} {a : K}

/-- The rational function has a regular representative at X = 0, with value u. -/
def OnAxis (f : RatPlane K) (u : Polynomial K) : Prop :=
  ∃ p q : Plane K, border q ≠ 0 ∧ border p = u*border q ∧ f*embed K q = embed K p

namespace OnAxis

theorem poly (p : Plane K) : OnAxis (embed K p) (border p) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem coeff (c : K) : OnAxis (base K c) (Polynomial.C c) :=
  (border_C c) ▸ poly (C c)

theorem zero : OnAxis (0 : RatPlane K) 0 := by simpa using poly (0 : Plane K)

theorem one : OnAxis (1 : RatPlane K) 1 := by simpa using poly (1 : Plane K)

theorem xzero : OnAxis (embed K (x K)) 0 := by simpa [border_x] using poly (x K)

theorem unique (hf : OnAxis f u) (hg : OnAxis f v) : u = v := by
  obtain ⟨p,q,hq,hp,he⟩ := hf
  obtain ⟨r,s,hs,hr,he'⟩ := hg
  have hh : p*s = r*q := by
    apply inj K
    rw [map_mul,map_mul,← he,← he',mul_right_comm]
  apply mul_right_cancel₀ (mul_ne_zero hq hs)
  have := congrArg (border (K := K)) hh
  rw [map_mul,map_mul,hp,hr] at this
  linear_combination this

theorem ne (hf : OnAxis f u) (hu : u ≠ 0) : f ≠ 0 :=
  fun h => hu (hf.unique (h.symm ▸ zero))

theorem mul (hf : OnAxis f u) (hg : OnAxis g v) : OnAxis (f*g) (u*v) := by
  obtain ⟨p,q,hq,hp,he⟩ := hf
  obtain ⟨r,s,hs,hr,he'⟩ := hg
  refine ⟨p*r,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · rw [map_mul,map_mul,hp,hr]; ring
  rw [map_mul,map_mul,← he,← he']; ring

theorem add (hf : OnAxis f u) (hg : OnAxis g v) : OnAxis (f+g) (u+v) := by
  obtain ⟨p,q,hq,hp,he⟩ := hf
  obtain ⟨r,s,hs,hr,he'⟩ := hg
  refine ⟨p*s+r*q,q*s,by rw [map_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,hp,hr]; ring
  rw [map_add,map_mul,map_mul,map_mul,← he,← he']; ring

theorem neg (hf : OnAxis f u) : OnAxis (-f) (-u) := by
  obtain ⟨p,q,hq,hp,he⟩ := hf
  exact ⟨-p,q,hq,by rw [map_neg,neg_mul,hp],by rw [map_neg,neg_mul,he]⟩

theorem sub (hf : OnAxis f u) (hg : OnAxis g v) : OnAxis (f-g) (u-v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : OnAxis f u) (n : ℕ) : OnAxis (f^n) (u^n) := by
  induction n with
  | zero => simpa using (one (K := K))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

theorem inv (hf : OnAxis f (Polynomial.C a)) (ha : a ≠ 0) :
    OnAxis f⁻¹ (Polynomial.C a⁻¹) := by
  have hn := hf.ne (by simpa using ha)
  obtain ⟨p,q,hq,hp,he⟩ := hf
  refine ⟨q,p,by rw [hp]; exact mul_ne_zero (by simpa using ha) hq,?_,?_⟩
  · rw [hp,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  rw [← he,inv_mul_cancel_left₀ hn]

theorem sum {ι : Type*} {s : Finset ι} {a : ι → RatPlane K} {b : ι → Polynomial K}
    (h : ∀ i ∈ s, OnAxis (a i) (b i)) : OnAxis (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (K := K))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem evaluate (hf : OnAxis f u) (hg : OnAxis g v) (P : Plane K) :
    ∃ p, OnAxis (atPair (base K) f g P) p := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨_,by rw [at_C]; exact coeff c⟩
  | add p q hp hq =>
    obtain ⟨_,hp⟩ := hp
    obtain ⟨_,hq⟩ := hq
    exact ⟨_,by rw [map_add]; exact hp.add hq⟩
  | mul_X p i hp =>
    obtain ⟨_,hp⟩ := hp
    rw [map_mul]
    fin_cases i
    · exact ⟨_,hp.mul (by change OnAxis (atPair _ _ _ (x K)) _; rw [at_x]; exact hf)⟩
    · exact ⟨_,hp.mul (by change OnAxis (atPair _ _ _ (y K)) _; rw [at_y]; exact hg)⟩

theorem integral (hf : OnAxis f u) (he : embed K P = embed K (x K)^n*f) :
    ∃ Q, embed K Q = f := by
  induction n generalizing P with
  | zero => exact ⟨P,by simpa using he⟩
  | succ n ih =>
    have hb : border P = 0 := by
      have hh := (xzero.pow (n+1)).mul hf
      rw [← he,zero_pow (by omega : n+1 ≠ 0),zero_mul] at hh
      exact (poly P).unique hh
    obtain ⟨Q,rfl⟩ := x_dvd hb
    rw [map_mul,pow_succ',mul_assoc] at he
    exact ih (mul_left_cancel₀ (sx_ne K) he)

end OnAxis

end J2.Cover
