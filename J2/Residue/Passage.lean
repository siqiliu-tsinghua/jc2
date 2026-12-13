module

public import J2.Poles.Split
public import J2.Residue.Unpad

/-!
# Passing a vanishing residue across a positive side

One strict gap bounds the total residue on the opposite face. A second
gap removes a complementary group of roots. A zoom then transports the
result to the next face, with explicit precision and coefficient index.
-/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R B : Plane K} {z : K}
  {m n k i j N M E F E' F' γ u a b : ℕ} {c : ℤ}

theorem Piece.full_order (h : Piece P Q B R m N) (hn : 0 < N)
    (hp : border P ≠ 0) (hd : (border P).natDegree = m) (z : K) :
    (border B).rootMultiplicity z = (border P).rootMultiplicity z := by
  obtain ⟨V,_,Z,_,_,he,_⟩ := h.data
  have hb := border_of_pad he hn
  rw [map_mul] at hb
  rw [hb] at hp hd ⊢
  rw [natDegree_mul h.monic.border_ne (right_ne_zero_of_mul hp),h.monic.border_degree] at hd
  have hv := order_le_degree (border V) z
  rw [rootMultiplicity_mul hp,show (border V).rootMultiplicity z = 0 by omega,add_zero]

theorem Vanishes.through (h : Vanishes P Q k N i)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*k))) (hq : Bound (inward a b) Q (-(n:ℤ)))
    (hn : a*k+(n+M) ≤ b*N) (he : j+n = b*i+a*(k-1)) :
    ∃ U S, Piece (reindex (inward a b) (-((a:ℤ)*k)) 1 P)
      (reindex (inward a b) (-(n:ℤ)) 1 Q) U S k M ∧ entry S j (k-1) = 0 := by
  obtain ⟨_,_,hw,hb',hr⟩ := h
  have hh := hw.zoom hk hb' ha hb hp hn
  rw [zoom_eq hq] at hh
  obtain ⟨S,hh',hs⟩ := hh.unpad
  refine ⟨_,S,hh',?_⟩
  rw [← entry_pad S j (k-1) n,← hs,he,entry_zoom a hb,hr]

variable [CharZero K] [IsAlgClosed K]

theorem Table.gap (h : Table P Q R m n γ) (hm : 0 < m) (hs : Source P Q E F c)
    (hc : c ≤ (E:ℤ)+F) (he : E+E' = m*γ) (hf : F+F' = n*γ)
    (hb : ((γ:ℤ)-c)*m ≤ E') (hu : i+u+(m-1)*γ = n*γ)
    (ht : ((E':ℤ)+u-F')*m < E') : entry R i (m-1) = 0 := by
  by_contra hr
  have hj := h.source hs hc he hf
  exact not_le_of_gt ht ((h.reverse (u+2*E'+1)).global_weight hm
    (by omega : u+2*E' < u+2*E'+1) ((h.reverse_entry hu).symm ▸ hr) hj hb)

theorem Piece.isolate (h : Piece P Q B R m N) (hz : (border B).rootMultiplicity z = k)
    (hk : 0 < k) (hm : k < m) (hi : i+2*E < N) (hr : entry R i (m-1) = 0)
    (hj : Source P Q E F c) (hc : c*↑(m-k:ℕ) ≤ E)
    (ht : ((E:ℤ)+i-F)*↑(m-k:ℕ) < E) :
    Vanishes (center z P) (center z Q) k N i := by
  have h' : Piece P Q B R (1*m) N := by simpa
  obtain ⟨_,_,W,v,_,_,_,_,hw,_,hv,he⟩ := h'.at_root (f := border B) (pow_one _).symm
    h.monic.border_monic h.monic.border_degree hz (by decide) hk hm (by omega : i < N)
  simp only [one_mul] at hw hv he
  have hh : v = 0 := by
    rw [hr] at he
    by_contra hn
    have hv' : entry W i (m-k-1) ≠ 0 := fun h₀ => hn (by rw [h₀,add_zero] at he; exact he.symm)
    exact not_le_of_gt ht (hw.global_weight (by omega) hi hv' hj hc)
  rw [hh] at hv
  exact hv

end J2.Residue
