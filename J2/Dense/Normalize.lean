module

public import J2.Dense.Reciprocal

/-! # Soundness of word normalization and of the overflow sentinel -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial Check.Packed

variable {K : Type*} [Field K] {x y z u v : K} {a b i j n w p : ℕ} {f : Polynomial ℕ}

theorem small_cut (n w : ℕ) : ∃ f : Polynomial ℕ,
    f.eval base = w &&& cut n 6 ∧ f.eval 1 ≤ 63*n := by
  induction n generalizing w with
  | zero => exact ⟨0,by simp [cut_zero],by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,hm⟩ := ih (w/base)
    refine ⟨C (w%2^6)+X*g,?_,?_⟩
    · rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,hg,cut_digit w n _ (by decide)]
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul]
    omega

theorem norm_cast [CharP K p] (w : ℕ) : ((w%p:ℕ):K) = w := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div w p)
  rwa [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K p,zero_mul,add_zero] at h

/-- Bounded length is checked after the operation. It only bounds the
mass of the representative used for a subsequent multiplication. -/
theorem normalized [CharP K p] (x : K) (hp : 1 < p) (hq : p ≤ 64)
    (hf : f.eval 1 < 2^29) (n : ℕ) :
    ∃ g : Polynomial ℕ, g.eval base = normalize p n (f.eval base) ∧
      (∀ k ≤ n, g.eval base < base^k → g.eval 1 ≤ 63*k) ∧
      g.eval₂ (Nat.castRingHom K) x = f.eval₂ (Nat.castRingHom K) x := by
  induction n generalizing f with
  | zero =>
    refine ⟨f,by simp [normalize,quot,cut_zero],?_,rfl⟩
    intro k hk hu
    obtain rfl : k = 0 := by omega
    rw [base_zero f (by simpa using hu),Polynomial.eval_zero]
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨i,g,rfl⟩ := Check.Packed.split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at hf
    obtain ⟨q,he,hm,hv⟩ := ih (f := g) (by omega)
    refine ⟨C (i%p)+X*q,?_,?_,?_⟩
    · rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,he,
        Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,normalize_succ hp hq (by omega) (by omega)]
    · intro k hk hu
      cases k with
      | zero =>
        rw [base_zero (C (i%p)+X*q) (by simpa using hu),Polynomial.eval_zero]
        exact Nat.zero_le _
      | succ k =>
        rw [pow_succ',Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X] at hu
        have ht := hm k (by omega) (Nat.lt_of_mul_lt_mul_left
          (lt_of_le_of_lt (Nat.le_add_left ..) hu))
        rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul]
        have := Nat.mod_lt i (show 0 < p by omega)
        omega
    simp only [eval₂_add,eval₂_C,eval₂_mul,eval₂_X,hv]
    exact congrArg (·+_) (norm_cast (K := K) (p := p) i)

def capacity := 240
def limit := base^capacity
def budget := 63*capacity

/-- The sentinel `limit` is propagated by the arithmetic operations.
A checked equality to zero necessarily rules it out. -/
def Means (x : K) (w : ℕ) (v : K) : Prop :=
  w < limit → ∃ f : Polynomial ℕ, f.eval base = w ∧ f.eval 1 ≤ budget ∧
    f.eval₂ (Nat.castRingHom K) x = v

theorem normalized_means [CharP K p] (hp : 1 < p) (hq : p ≤ 64) (hf : f.eval 1 < 2^29)
    (hc : f.eval base = w) (he : f.eval₂ (Nat.castRingHom K) x = v) :
    Means x (normalize p (2*capacity) w) v := by
  rw [← hc,← he]
  intro hs
  obtain ⟨g,h₁,h₂,h₃⟩ := normalized x hp hq hf (2*capacity)
  exact ⟨g,h₁,h₂ capacity (by decide) (h₁.trans_lt hs),h₃⟩

theorem Means.zero (h : Means x 0 v) : v = 0 := by
  obtain ⟨f,hf,_,hv⟩ := h (show 0 < limit by exact pow_pos (by decide) _)
  rw [base_zero f hf,eval₂_zero] at hv
  exact hv.symm

end J2.Dense
