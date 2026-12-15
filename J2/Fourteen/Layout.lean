module

public import J2.Fourteen.Setup
public import J2.LogBlock.Center
public import J2.LogBlock.Divide

/-! # Separating blocks at zero, at minus one and at an isolated quintic -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial IsLocalRing Good LogBlock

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

/-- A factor of the first polynomial together with the local logarithmic equation.
The remaining polynomial in the pair is existential. -/
def Piece (e : ℕ) (p q : E[X]) (d : O) (A : O[X]) : Prop :=
  ∃ B H : O[X], A.map red = p ∧ B.map red = q ∧ Block e A B d H

def Fixed (i j : ℕ) (d : O) (A : O[X]) := Piece 1 (X^i) (X^j) d A
def Moving (i j : ℕ) (d : O) (A : O[X]) := Piece 0 ((X+C 1)^i) ((X+C 1)^j) d A
def Pure (t : E) (d : O) (A : O[X]) := Piece 0 (X^5+C t) 1 d A

theorem Piece.split [IsAlgClosed K] {p q r l : E[X]}
    (h : Piece e (p*r) (q*l) d P) (hp : p.Monic) (hq : q.Monic)
    (hr : r.Monic) (hl : l.Monic) (hc : IsCoprime (product e p q) (r*l)) :
    ∃ A B : O[X], P = A*B ∧ Piece e p q d A ∧ Piece 0 r l d B := by
  obtain ⟨Q,H,hf,hg,hs⟩ := h
  obtain ⟨A,C,B,D,V,W,h₁,_,ha,hc',hb,hd,hA,hB,_⟩ := hs.split hp hq hr hl hf hg hc
  exact ⟨A,B,h₁,⟨C,V,ha,hc',hA⟩,⟨D,W,hb,hd,hB⟩⟩

theorem Piece.origin [IsAlgClosed K] {r l : E[X]} (h : Piece 1 (X^i*r) (X^j*l) d P)
    (hr : r.Monic) (hl : l.Monic) (ha : r.eval 0 ≠ 0) (hb : l.eval 0 ≠ 0) :
    ∃ A B : O[X], P = A*B ∧ Fixed i j d A ∧ Piece 0 r l d B := by
  have hc := (coprime_linear (A:=r*l) (t:=0)
    (by rw [eval_mul];exact mul_ne_zero ha hb)).symm
  rw [map_zero,sub_zero] at hc
  exact h.split (monic_X_pow _) (monic_X_pow _) hr hl
    (by rw [product,pow_one];exact hc.mul_left (hc.pow_left.mul_left hc.pow_left))

theorem Piece.off [IsAlgClosed K]
    (h : Piece 0 ((X+C 1)^i*(X^5+C t)) ((X+C 1)^j) d P) (ht : t ≠ 1) :
    ∃ A B : O[X], P = A*B ∧ Moving i j d A ∧ Pure t d B := by
  have hc := (coprime_linear (A:=X^5+C t) (t:=-1) (by
    rw [eval_add,eval_X_pow,eval_C]
    norm_num
    rw [add_comm,← sub_eq_add_neg]
    exact sub_ne_zero.mpr ht)).symm
  rw [map_neg,sub_neg_eq_add] at hc
  rw [← mul_one ((X+C 1:E[X])^j)] at h
  exact h.split ((monic_X_add_C _).pow _) ((monic_X_add_C _).pow _)
    (monic_X_pow_add_C _ (by decide)) monic_one
    (by rw [product,pow_zero,one_mul,mul_one]; exact hc.pow_left.mul_left hc.pow_left)

theorem Fixed.zoom [IsAlgClosed K] (h : Fixed i j d P) (hb : red d = 0) (hn : d ≠ 0)
    (hd : 0 < i+j) :
    P.natDegree = i ∧ ∃ Q U : O[X], Q.natDegree = j ∧ Nonempty (Zoom 1 P Q d U) := by
  obtain ⟨Q,U,hp,hq,hs⟩ := h
  obtain ⟨df,dg,hz⟩ := hs.fixed hp hq hb hn hd
  exact ⟨df,Q,U,dg,hz⟩

theorem Moving.center [IsAlgClosed K] (h : Moving i j d P) (hi : (i:E) ≠ 0)
    (hb : red d = 0) (hn : d ≠ 0) (hd : 1 < i+j) :
    ∃ (a : O) (F G H : O[X]), red a = 1 ∧ P = taylor a F ∧ F.natDegree = i ∧
      G.natDegree = j ∧ LogBlock.Centered 0 F ∧ Nonempty (Zoom 0 F G d H) := by
  obtain ⟨Q,U,hp,hq,hs⟩ := h
  exact hs.center hp hq hi hb hn hd

theorem Pure.factor [CharZero K] (h : Pure t d P) : P.Monic ∧ P.natDegree = 5 ∧
    red (P.coeff 0) = t ∧ ∃ U : O[X], derivative P = C d*U := by
  obtain ⟨Q,U,hp,hq,hs⟩ := h
  have hz := hs.second.natDegree_map red
  rw [hq,natDegree_one] at hz
  have he := eq_one_of_monic_natDegree_zero hs.second hz.symm
  subst Q
  refine ⟨hs.first,?_,?_,U,hs.pure⟩
  · rw [← hs.first.natDegree_map red,hp,natDegree_X_pow_add_C]
  rw [← coeff_map,hp]
  simp [coeff_X_pow]

end J2.Fourteen
