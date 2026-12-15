module

public import J2.CommonRow.Index
public import J2.Poles.Cancel

/-! # Preservation of the common leading coefficient through a split -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q T U V W : Plane K}
    {f g h : K[X]} {r s A B D H d t u n i j k l a b m : ℕ} {z p q J : K}
    {F : ℕ → Plane K → Plane K → Plane K} {c : ℕ} {w : Weight}

/-- At the vertex common to two first rows the coefficient is unchanged. -/
theorem First.common_entry (e : First T i g) (e' : First U j h)
    (hb : 0 < b) (v : zoom a b T = x K^m*U) (he : b*i+a*l = m+j) :
    h.coeff l = g.coeff l := by
  have ht := e'.pad m
  rw [← v] at ht
  rw [← ht.entry,← he,entry_zoom _ hb,e.entry]

variable [CharZero K] [IsAlgClosed K]

/-- The chosen correction, including all lower coefficients, is kept
at a split. Its leading coefficient is the parent's first amplitude. -/
theorem Expansion.split_at {N : ℕ}
    (e : CommonRow.Expansion r s F) (ht : First (F D P Q) i g)
    (hl : Law D (r*s*D) n f i g) (hi : i < n)
    (hz : f.rootMultiplicity z = k)
    (path : Shifts r s c k (Residue.center z P) (Residue.center z Q) U V) (h : Chart U V r s D c k)
    (t : Tie U V r s k a b) (cut : Cut r s D c k a b d N) (sp : Split U V W r s k a b)
    (hw : 0 < (col W).rootMultiplicity p) (hp : (col W).rootMultiplicity p < k)
    (hj : i*d = D*j) (hm : D*l+i*k = r*s*D*k) :
    ∃ G, First (F d (Cluster.focus a b (r*k) U) (Cluster.focus a b (s*k) V)) j G ∧
      G.natDegree = l ∧ G.coeff l = amplitude g l z := by
  obtain ⟨hf,hk,h₁,h₂⟩ := sp.normalized t
  have ho := GD.unit_order (sp.col_ne t.bp) p
  have hc : Column r s d ((r+s)*d-N) (Cluster.focus a b (r*k) U)
      (Cluster.focus a b (s*k) V) (GD.unitLeading (col W)) :=
    ⟨h.rp,cut.dp,Nat.sub_lt (cut.ep.trans_le cut.bound) cut.ep,hf.ne_zero,
      ⟨p,by rwa [ho],by rwa [ho,hk]⟩,h₁,h₂,Cluster.source h t cut⟩
  obtain ⟨j',G,he⟩ := hc.exists_first e
  have hg := hc.law e he
  have hv := e.shifts (e.center ht z) path
  have hd := cut.weight.symm.trans (add_comm _ _)
  have hh := e.focus hd t.first t.second
  have hj' : j' = j := Nat.mul_left_cancel h.dp
    (((transport t.bp hd hz hk hv he hh hl hg).2 hi).symm.trans hj)
  subst j'
  have hg' := hg.degree
  rw [hk] at hg'
  refine ⟨G,he,?_,hv.common_entry he t.bp hh ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h.dp cut.dp)
    linear_combination D*hg' - d*hm + k*hj
  apply Nat.eq_of_mul_eq_mul_left h.dp
  linear_combination a*hm + i*hd + hj

end J2.CommonRow
