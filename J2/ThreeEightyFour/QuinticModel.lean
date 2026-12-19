module

public import J2.ThreeEightyFour.QuinticNormalize

/-! # Evaluation of all four leading polynomials at one coordinate -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Check.Box

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

namespace Fit

def small : ℕ → Form
  | 0 => 1
  | 1 => 1
  | 2 => .fst
  | 3 => coordC
  | 4 => coordD
  | _ => 0

def spread (v : ℕ → Form) (i : ℕ) : Form :=
  if 3 ∣ i then v (i/3) else 0

structure Model (f G t u : K[X]) (z : K) : Prop where
  root : Form.eval (env f z) modulus = 0
  small : ∀ i, Form.eval (env f z) (spread small i) = f.coeff i
  large : ∀ i, Form.eval (env f z) (spread large i) = G.coeff i
  t : ∀ i, Form.eval (env f z) (spread t1 i) = t.coeff i
  u : ∀ i, Form.eval (env f z) (spread u1 i) = u.coeff i

theorem unpack {v : ℕ → Form} {e : Env K} {k : ℕ}
    (hs : ∀ i, ¬ 3 ∣ i → p.coeff i = 0) (hd : p.natDegree ≤ 3*k)
    (h : ∀ i ≤ k, Form.eval e (v i) = third p i)
    (hz : ∀ i, k < i → v i = 0) (i : ℕ) :
    Form.eval e (spread v i) = p.coeff i := by
  unfold spread
  split
  next hi =>
    obtain ⟨j,rfl⟩ := hi
    rw [Nat.mul_div_cancel_left _ (by decide)]
    by_cases hj : j ≤ k
    · exact h j hj
    · rw [hz j (by omega),Form.eval_ofNat,Nat.cast_zero,
        coeff_eq_zero_of_natDegree_lt (by omega)]
  next hi => rw [hs _ hi,Form.eval_ofNat,Nat.cast_zero]

variable [CharP K 43]

theorem data (h : Profile f G t u) (ha : f.coeff 3 = 1) (z : K) : Model f G t u z := by
  let e := env f z
  have hF := regular h ha z
  have hg : Zeroes e gaps1 :=
    gaps h hF (by rw [g1,Form.eval_ofNat,Nat.cast_one]) check_g1
  have hr := hg.infer_rows (by decide) (by decide) coordCheck
  have hb : Zeroes e [modulus,Form.snd-coordC,Form.third-coordD,
      g1 1 - large 1,g1 2 - large 2,g1 3 - large 3,g1 4 - large 4,g1 5 - large 5] := hr
  simp only [Zeroes,Form.eval_sub,sub_eq_zero] at hb
  obtain ⟨hm,hc,hd,h₁,h₂,h₃,h₄,h₅,_⟩ := hb
  have hG := matches_at h.f0 h.g0 h.fs h.pair (by decide : 3*8 < 27) (by decide) hF
    (by rw [g1,Form.eval_ofNat,Nat.cast_one]) check_g1
  have ht := matches_at h.f0 h.t0 h.fs (m := 1) (n := 6) (G := t)
    (by rw [pow_one]; exact h.first) (by decide : 3*1 < 6) (by decide) hF
    (by rw [t1,Form.eval_ofNat,Nat.cast_one]) check_t1
  have hu := matches_at h.f0 h.u0 h.fs h.second (by decide : 3*2 < 8) (by decide) hF
    (by rw [u1,Form.eval_ofNat,Nat.cast_one]) check_u1
  refine ⟨hm,unpack (k := 4) h.fs h.df ?_ ?_,unpack (k := 5) h.gs h.dg ?_ ?_,
    unpack (k := 1) h.ts h.dt ht ?_,unpack (k := 2) h.us h.du hu ?_⟩
  · intro i hi
    rw [← hF]
    interval_cases i
    · rfl
    · rfl
    · rfl
    · exact hc.symm
    · exact hd.symm
  · intro i hi
    obtain ⟨j,rfl⟩ : ∃ j, i = j+5 := ⟨i-5,by omega⟩
    rfl
  · intro i hi
    rw [← hG i (by omega)]
    interval_cases i
    · rfl
    · exact h₁.symm
    · exact h₂.symm
    · exact h₃.symm
    · exact h₄.symm
    · exact h₅.symm
  · intro i hi
    obtain ⟨j,rfl⟩ : ∃ j, i = j+6 := ⟨i-6,by omega⟩
    rfl
  · intro i hi
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    rfl
  · intro i hi
    obtain ⟨j,rfl⟩ : ∃ j, i = j+3 := ⟨i-3,by omega⟩
    rfl

end Fit

end J2.ThreeEightyFour.Quintic
