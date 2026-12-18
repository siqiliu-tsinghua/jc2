module

public import J2.Seven360.Double.Sites

/-! # The quadratic minor at the two-site configuration -/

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

theorem isolate {F G : K[X]} (h : Sites 20 P Q f J s M) (c : Grid P Q Z s)
    (hc : s.card = 2) (hz : z ∈ s) (hn : 92 ≤ n)
    (t : Read P (vertical (nodes (s.erase z)*F)*Q) T 40 n G) :
    At 4 G (((derivative (nodes s)).eval z^6)⁻¹*entry (center z Z) 4 6*F.eval z) := by
  have hd : X^4 ∣ G := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    have hh := c.zero h (k := 13) (by omega) hn t (by decide : 0 ≤ 7)
      (by simp) (i := i*2) (by omega)
    rwa [coeff_expand_mul (by decide : 0 < 2)] at hh
  obtain ⟨p,L,hp,ha,he⟩ := c.reading h (k := 13) (by omega) hn (by decide : 4 < 8) t
  obtain ⟨D,hD⟩ := c.dvd h (i := 4) (k := 6) (by decide)
  rw [hD,show nodes (s.erase z)*F*(nodes s^6*D) =
    nodes s^6*nodes (s.erase z)*(D*F) by ring] at he
  have hh : G.coeff 4 = ((derivative (nodes s)).eval z^6)⁻¹*entry (center z Z) 4 6*F.eval z := by
    rw [Seven348.Cleared.lead hz hD,← ha,proper_value hz (by omega) hp he,
      eval_mul,inv_mul_cancel_left₀ (pow_ne_zero _ (nodes_simple hz))]
  obtain ⟨W,hW⟩ := hd
  refine ⟨W,hW,?_⟩
  rw [hW,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero] at hh
  exact hh

theorem second (h : Sites 20 P Q f J {z,w} M) (hne : z ≠ w) (hn : 92 ≤ n)
    (t : Minors.Table P Q T 40 n 1 L') :
    X^8 ∣ (principal L' 2).det ∧ (principal L' 2).det.coeff 8 ≠ 0 := by
  let s : Finset K := {z,w}
  have hz : z ∈ s := by simp [s]
  have hw : w ∈ s := by simp [s]
  have hs : s.card = 2 := by simp [s,hne]
  let pos : Fin 2 → K := ![z,w]
  have hp (i : Fin 2) : pos i ∈ s := by fin_cases i <;> simp [pos,s]
  let W (i : Fin 2) := nodes (s.erase (pos i))
  have hW (r : Fin 2) : (W r).natDegree ≤ 1 := by
    rw [show W r = _ from rfl,nodes_degree,Finset.card_erase_of_mem (hp r),hs]
  obtain ⟨Z,c⟩ := h.clear
  obtain ⟨A,ha,d,hd⟩ := t.change_scale (Equiv.refl _) W hW
  let e (u : K) := ((derivative (nodes s)).eval u^6)⁻¹*entry (center u Z) 4 6
  have he (u : K) (hu : u ∈ s) : e u ≠ 0 := by
    have hh := (c.angular h hu (a := 1) one_ne_zero).1
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (nodes_simple hu))) (by simpa [ray] using hh)
  let G : Matrix (Fin 2) (Fin 2) K := .of fun i j => e (pos i)*(W j).eval (pos i)
  have hg : G.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have h₀ : W 0 = X-C w := by
      change nodes (({z,w} : Finset K).erase z) = _
      rw [Finset.erase_insert (by simp [hne])]
      simp [nodes]
    have h₁ : W 1 = X-C z := by
      change nodes (({z,w} : Finset K).erase w) = _
      rw [Finset.pair_comm,Finset.erase_insert (by simp [hne.symm])]
      simp [nodes]
    simp [G,h₀,h₁,pos,he z hz,he w hw,sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm]
  have hf (i j : Fin 2) : At (4+0) (A i j) (G i j) := by
    have ht := ha i j
    rw [← map_mul] at ht
    exact isolate h c hs (hp i) hn ht
  have hd' := At.det (r := fun _ => 4) (s := fun _ => 0) hf
  rw [show (∑ _ : Fin 2, (4:ℕ))+(∑ _ : Fin 2, (0:ℕ)) = 8 by decide] at hd'
  have ht := hd'.coeff.trans_ne hg
  rw [hd] at ht
  refine ⟨X_pow_dvd_iff.mpr ?_,right_ne_zero_of_mul ht⟩
  intro j hj
  exact (mul_eq_zero.mp ((hd j).symm.trans (hd'.smaller hj).coeff)).resolve_left
    (left_ne_zero_of_mul ht)

end Double

end J2.Seven360
