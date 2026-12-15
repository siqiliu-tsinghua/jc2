module

public import J2.LogBlock.Center

/-! # Removing one early residue and locating the remaining block -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}

/-- The block at a chosen residue and the pair left over after removing it. -/
structure SplitAt (e : ℕ) (P Q : O[X]) (b : O) (z : E) (i j : ℕ) where
  A : O[X]
  B : O[X]
  U : O[X]
  F : O[X]
  G : O[X]
  V : O[X]
  first : P = A*F
  second : Q = B*G
  rest : Block e A B b U
  piece : Block 0 F G b V
  fp : F.map red = (X-C z)^i
  gq : G.map red = (X-C z)^j
  left : A.natDegree+i = P.natDegree
  right : B.natDegree+j = Q.natDegree

variable {z : ResidueField O}

theorem Block.split_at [IsAlgClosed K] (h : Block e P Q b U) (hz : z ≠ 0 ∨ e = 0)
    (hi : (P.map red).rootMultiplicity z = i) (hj : (Q.map red).rootMultiplicity z = j) :
    Nonempty (SplitAt e P Q b z i j) := by
  obtain ⟨p,hp,hf,h₁⟩ := isolate (h.first.map red) z
  obtain ⟨q,hq,hg,h₂⟩ := isolate (h.second.map red) z
  rw [hi] at hf
  rw [hj] at hg
  have hx : z^e ≠ 0 := by
    rcases hz with hz|hz
    · exact pow_ne_zero _ hz
    rw [hz,pow_zero];exact one_ne_zero
  have hc := coprime_linear (A:=product e p q) (t:=z) (by
    rw [product,eval_mul,eval_pow,eval_X,eval_mul]
    exact mul_ne_zero hx (mul_ne_zero h₁ h₂))
  obtain ⟨A,B,F,G,H,V,he,he',ha,hb,hF,hG,hr,hs,_⟩ := h.split hp hq
    ((monic_X_sub_C z).pow _) ((monic_X_sub_C z).pow _) hf hg
    (hc.pow_right.mul_right hc.pow_right)
  refine ⟨⟨A,B,H,F,G,V,he,he',hr,hs,hF,hG,?_,?_⟩⟩
  · rw [he,hr.first.natDegree_mul hs.first,← hs.first.natDegree_map red,hF,natDegree_pow,
      natDegree_X_sub_C,mul_one]
  rw [he',hr.second.natDegree_mul hs.second,← hs.second.natDegree_map red,hG,natDegree_pow,
    natDegree_X_sub_C,mul_one]

theorem full_power {f : K[X]} (hf : f.Monic) (t : K)
    (h : f.rootMultiplicity t = f.natDegree) : f = (X-C t)^f.natDegree := by
  obtain ⟨p,hp,he,_⟩ := isolate hf t
  have hd := congrArg natDegree he
  rw [hp.natDegree_mul ((monic_X_sub_C _).pow _),natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  rw [eq_one_of_monic_natDegree_zero hp (by omega),one_mul,h] at he
  exact he

variable [IsAlgClosed K] [CharZero K] [CharP (ResidueField O) 5]

theorem Block.still (h : Block 1 P Q b U) (hb : red b = 0)
    (hr : Rigid 1 P.natDegree Q.natDegree) :
    P.map red = X^P.natDegree ∧ Q.map red = X^Q.natDegree := by
  let := Good.closed_residue O
  have aux (z : E) (hz : z ≠ 0) :
      (P.map red).rootMultiplicity z+(Q.map red).rootMultiplicity z = 0 := by
    by_contra hn
    have hp := order_le_degree (P.map red) z
    have hq := order_le_degree (Q.map red) z
    rw [h.first.natDegree_map] at hp
    rw [h.second.natDegree_map] at hq
    exact one_ne_zero (hr _ _ hp hq (Nat.pos_of_ne_zero hn) (h.outside hb z (.inl hz))).1
  constructor
  · by_contra hn
    rw [← h.first.natDegree_map red] at hn
    obtain ⟨t,ht,hh⟩ := nonzero_root (h.first.map red) hn
    have := aux t ht
    omega
  by_contra hn
  rw [← h.second.natDegree_map red] at hn
  obtain ⟨t,ht,hh⟩ := nonzero_root (h.second.map red) hn
  have := aux t ht
  omega

theorem Block.together (h : Block 0 P Q b U) (hb : red b = 0)
    (hr : Rigid 0 P.natDegree Q.natDegree) (hp : 0 < P.natDegree) :
    ∃ t : E, P.map red = (X-C t)^P.natDegree ∧ Q.map red = (X-C t)^Q.natDegree := by
  let := Good.closed_residue O
  have hd : (P.map red).degree ≠ 0 := by
    rw [degree_eq_natDegree (h.first.map red).ne_zero,h.first.natDegree_map]
    exact_mod_cast hp.ne'
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hd
  have hm := (rootMultiplicity_pos (h.first.map red).ne_zero).mpr ht
  have hx := order_le_degree (P.map red) t
  have hy := order_le_degree (Q.map red) t
  rw [h.first.natDegree_map] at hx
  rw [h.second.natDegree_map] at hy
  obtain ⟨_,he,hf⟩ := hr _ _ hx hy (by omega) (h.outside hb t (.inr rfl))
  refine ⟨t,?_,?_⟩
  · rw [← h.first.natDegree_map red]
    exact full_power (h.first.map red) t (by rw [h.first.natDegree_map,he])
  rw [← h.second.natDegree_map red]
  exact full_power (h.second.map red) t (by rw [h.second.natDegree_map,hf])

end J2.LogBlock
