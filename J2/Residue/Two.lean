module

public import J2.Poles.Split
public import J2.Residue.Unpad
public import J2.Residue.PowerEquality

/-! # Tracking two residues through centered and ramified coordinates -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q U V B R : Plane K} {z w v t : K}
  {m n k i j l a b N M E F γ r s c p : ℕ}

def AtIndex (P Q : Plane K) (m N i : ℕ) (v : K) : Prop :=
  ∃ B R, Piece P Q B R m N ∧ entry R i (m-1) = v

theorem Value.power_path (h : Value Q (P^p) m N i v) (hm : 0 < m)
    (path : Shifts r s c k P Q U V) : Value V (U^p) m N i v := by
  induction path with
  | refl => exact h
  | @push _ _ _ _ z _ t _ _ _ ih => simpa only [map_pow] using ih.shift hm t.ap z

theorem Value.next (h : Value P Q m N i v)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hj : j+a*n = b*i+a*(m-1)) (hn : a*m+(a*n+M) ≤ b*N) :
    AtIndex (reindex (inward a b) (-((a:ℤ)*m)) 1 P)
      (reindex (inward a b) (-((a:ℤ)*n)) 1 Q) m M j v := by
  obtain ⟨B,R,hp',he,hr⟩ := h
  have ht := hp'.zoom hm he ha hb hp hn
  rw [← Nat.cast_mul] at hq ⊢
  rw [zoom_eq hq] at ht
  obtain ⟨S,ht',hs⟩ := ht.unpad
  refine ⟨_,S,ht',?_⟩
  rw [← entry_pad S j (m-1) (a*n),← hs,hj,entry_zoom _ hb,hr]

theorem Value.next_power (h : Value Q (P^p) n N i v)
    (hm : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hj : j+a*(m*p) = b*i+a*(n-1)) (hn : a*n+(a*(m*p)+M) ≤ b*N) :
    AtIndex (reindex (inward a b) (-((a:ℤ)*n)) 1 Q)
      ((reindex (inward a b) (-((a:ℤ)*m)) 1 P)^p) n M j v := by
  rw [← hp.reindex_pow,show (p:ℤ)* -((a:ℤ)*m) = -((a:ℤ)*↑(m*p:ℕ)) by push_cast; ring]
  exact h.next hm ha hb hq (by rw [← show (p:ℤ)* -((a:ℤ)*m) =
    -((a:ℤ)*↑(m*p:ℕ)) by push_cast; ring]; exact hp.pow p) hj hn

theorem Piece.centered (h : Piece P Q B R m N) (hm : 0 < m)
    (he : border B = (X-C z)^m) (i : ℕ) :
    Value (center z P) (center z Q) m N i (entry R i (m-1)) := by
  refine ⟨_,_,h.shift z,?_,shift_entry h.low hm z i⟩
  rw [border_center,he,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]

theorem AtIndex.split (h : AtIndex P Q (k+l) N i v) (hk : 0 < k) (hl : 0 < l)
    (hi : i < N) (ht : t ≠ 0) (hz : z ≠ w)
    (hp : border P = C t*((X-C z)^k*(X-C w)^l)) :
    ∃ u u' : K, Value (center z P) (center z Q) k N i u ∧
      Value (center w P) (center w Q) l N i u' ∧ v = u+u' := by
  obtain ⟨B,R,hb,hr⟩ := h
  have h₁ := (monic_X_sub_C z).pow k
  have h₂ := (monic_X_sub_C w).pow l
  have he := hb.border_of_degree (by omega) (h₁.mul h₂)
    (by rw [h₁.natDegree_mul h₂]; simp) ht hp
  have hc := coprime_linear (z := z) (v := X-C w) (by simp [sub_ne_zero.mpr hz])
  obtain ⟨_,_,_,_,hU,hV,hu,hv,hs⟩ := hb.split hk hl h₁ (by simp) h₂ (by simp) he hc.pow hi
  exact ⟨_,_,hU.centered hk hu i,hV.centered hl hv i,hr.symm.trans hs⟩

theorem AtIndex.only [CharZero K] [IsAlgClosed K] (h : AtIndex P Q (k+l) N i v)
    (hk : 0 < k) (hl : 0 < l) (hi : i+2*E < N) (ht : t ≠ 0) (hz : z ≠ w)
    (hp : border P = C t*((X-C z)^k*(X-C w)^l))
    (hj : PowerSource P Q E F c) (hc : (c:ℤ)*l ≤ E) (hs : ((E:ℤ)+i-F)*l < E) :
    Value (center z P) (center z Q) k N i v := by
  obtain ⟨u,u',hu,⟨B,R,hU,h₀,hR⟩,rfl⟩ := h.split hk hl (by omega) ht hz hp
  have hw : u' = 0 := by
    by_contra hh
    exact hs.not_ge (hU.power_weight hl h₀ hi (hR.trans_ne hh) (hj.centered w) hc)
  rwa [hw,add_zero]

theorem Source.swap {c : ℤ} (h : Source P Q E F c) : Source Q P F E c := by
  obtain ⟨a,ha⟩ := h
  refine ⟨-a,?_⟩
  rw [add_comm (F:ℤ),map_neg,neg_mul,← ha]
  unfold localJac
  ring

theorem Table.power_vanish [CharZero K] [IsAlgClosed K] {G H : ℕ}
    (h : Table P Q R m n γ) (hm : 0 < m) (hγ : 0 < γ) (hj : Source P Q E F c)
    (hc : (c:ℤ) ≤ E+(F:ℤ)) (he : E+G = m*γ) (hf : F+H = n*γ)
    (hg : ((γ:ℤ)-c)*m ≤ G) (hi : i+j+(m-1)*γ = n*p*γ)
    (ht : ((G:ℤ)+j-↑(H*p:ℕ))*m < G) (N : ℕ) : AtIndex P (Q^p) m N i 0 := by
  have hv : Bound (dir 1 γ) (Q^p) (↑(n*p:ℕ)*(γ:ℤ)) := by
    rw [Nat.cast_mul,mul_comm (n:ℤ),mul_assoc]
    exact h.second.pow p
  obtain ⟨S,hs⟩ := table h.monic hm hγ h.first hv
  refine ⟨_,S,hs.forward N,?_⟩
  by_contra hn
  have hu := (h.source hj hc he hf).power p
  rw [← h.invert_power] at hu
  have hw := hs.reverse_entry hi
  exact ht.not_ge ((hs.reverse (j+2*G+1)).power_global hm (Nat.lt_succ_self _)
    (hw.trans_ne hn) hu hg)

end J2.Residue
