module

public import J2.Seven360.Double.Tone

/-! # Weighted moments of the two-center grid -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Minors Hankel

omit [CharZero K] [IsAlgClosed K] in
theorem linear_remainder {G L : K[X]} (hne : z ≠ w) (hg : G.natDegree ≤ 13)
    (he : G = nodes {z,w}^6*B-nodes {z,w}^7*L) :
    (z-w)*G.coeff 13 = B.eval z-B.eval w := by
  let F := nodes {z,w}
  let R := B-F*L
  have h₀ : G = F^6*R := by rw [he];unfold F R;ring
  have hm : (F^6).Monic := (nodes_monic _).pow _
  have hd : (F^6).natDegree = 12 := by
    rw [natDegree_pow,show F = _ from rfl,nodes_degree];simp [hne]
  have h₁ : R.natDegree ≤ 1 := by
    by_cases hn : R = 0
    · simp [hn]
    rw [h₀,natDegree_mul hm.ne_zero hn,hd] at hg
    omega
  have h₂ : G.coeff 13 = R.coeff 1 := by
    conv_lhs => rw [h₀,eq_X_add_C_of_natDegree_le_one h₁]
    rw [mul_add,← mul_assoc,coeff_add,show 13 = 12+1 by decide,coeff_mul_X,
      coeff_mul_C,coeff_mul_C,coeff_eq_zero_of_natDegree_lt (by omega : (F^6).natDegree < 12+1),
      ← hd,coeff_natDegree,hm.leadingCoeff]
    ring
  have h₃ (v : K) (hv : v ∈ ({z,w} : Finset K)) :
      B.eval v = R.coeff 1*v+R.coeff 0 := by
    have hr : R.eval v = B.eval v := by simp [R,F,nodes_split hv]
    rw [← hr]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h₁]
    simp
  rw [h₂,h₃ z (by simp),h₃ w (by simp)]
  ring

theorem weighted (h : Sites 20 P Q f J {z,w} M) (c : Grid P Q Z {z,w})
    (hne : z ≠ w) (hn : 92 ≤ n) (hl : l ≤ 6)
    (t : Read P (vertical (X^j*nodes {z,w}^l)*Q) T 40 n A) :
    At (4+l/2) A (if 2 ∣ l then
      z^j*signal {z,w} Z z (l/2)+w^j*signal {z,w} Z w (l/2) else 0) := by
  have h₀ : 7*({z,w} : Finset K).card = 13+1 := by simp [hne]
  have hv (i : ℕ) (hi : i*2 < 8+l) : A.coeff i = 0 := by
    have hh := c.zero h h₀ hn t (by omega : l ≤ 7) (dvd_mul_left _ _) hi
    rwa [coeff_expand_mul (by decide : 0 < 2)] at hh
  split
  next he =>
    obtain ⟨i,rfl⟩ := he
    rw [Nat.mul_div_cancel_left _ (by decide)]
    obtain ⟨G,L,hG,hA,hg⟩ := c.reading h h₀ hn (by omega : 4+i < 8) t
    obtain ⟨B,hB⟩ := c.dvd h (i := 4+i) (k := 6-2*i) (by omega)
    rw [hB,show X^j*nodes {z,w}^(2*i)*(nodes {z,w}^(6-2*i)*B) =
      nodes {z,w}^6*(X^j*B) by rw [mul_assoc,← mul_assoc (nodes {z,w}^(2*i)),← pow_add,Nat.add_sub_of_le (by omega)];ring] at hg
    have hh := linear_remainder hne hG hg
    have hz : z ∈ ({z,w} : Finset K) := by simp
    have hw : w ∈ ({z,w} : Finset K) := by simp
    have de (u v : K) (hu : u ≠ v) : (derivative (nodes {u,v})).eval u = u-v := by
      rw [nodes_split (by simp : u ∈ ({u,v} : Finset K)),Finset.erase_insert (by simp [hu])]
      simp [nodes]
    rw [hA,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,eval_X,
      measure hz (by omega) hB,measure hw (by omega) hB,de z w hne,
      show (derivative (nodes {z,w})).eval w = w-z by rw [Finset.pair_comm];exact de w z hne.symm] at hh
    have ht : A.coeff (4+i) = z^j*signal {z,w} Z z i+w^j*signal {z,w} Z w i := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
      linear_combination hh
    rw [← ht]
    exact spot (X_pow_dvd_iff.mpr fun k hk => hv k (by omega))
  exact At.zero (X_pow_dvd_iff.mpr (fun k hk => hv k (by omega)) : X^(4+l/2+1) ∣ A)
    (by omega)

end Double

end J2.Seven360
