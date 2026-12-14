module

public import J2.Residue.WeightedKill

/-! # Residue bounds after removing the order of an auxiliary numerator -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q B R G : Plane K} {m k a b i N E F r : ℕ}
    {c t : ℤ} {z : K}

/-- A surviving residue at the selected pole must still satisfy the
weight bound after an arbitrary allowable blow-up. A numerator divisible
by the r-th power of the new parameter lowers the tested weight by r. -/
structure WeightedPole (P G : Plane K) (E : ℕ) (t : ℤ) (z : K) (k : ℕ) : Prop where
  pos : 0 < k
  order : (border P).rootMultiplicity z = k
  weight : (E:ℤ) ≤ t*k
  sharp : 0 < E → t*k = E → Bound (inward 1 1) (center z P) (-(k:ℤ))
  descend : ∀ {a b r : ℕ}, 0 < a → 0 < b → a*k ≤ b*E →
    Bound (inward a b) (center z P) (-((a:ℤ)*k)) →
    x K^r ∣ zoom a b (center z G) →
    ∃ (w : K) (l : ℕ), 0 < l ∧ l ≤ k ∧
      (border (reindex (inward a b) (-((a:ℤ)*k)) 1 (center z P))).rootMultiplicity w = l ∧
      (↑(b*E-a*k:ℕ):ℤ) ≤ ((b:ℤ)*t-a-r)*l

variable [CharZero K] [IsAlgClosed K]

theorem Piece.weighted_pole (h : Piece P (G*Q) B R m N) (hm : 0 < m)
    (hi : i+2*E < N) (hr : entry R i (m-1) ≠ 0)
    (hs : Source P Q E F c) (hc : c ≤ 0) :
    ∃ z k, WeightedPole P G E ((E:ℤ)+i-F) z k := by
  obtain ⟨z,k,U,W,hk,_,hz,hw,hu,hn⟩ := h.pole hm (by omega : i < N) hr
  have h₁ := (hs.multiple G).centered z
  have h₂ : c*k ≤ E := (mul_nonpos_of_nonpos_of_nonneg hc
    (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _)
  refine ⟨z,k,hk,hz,hw.power_weight hk hu hi hn h₁ h₂,
    hw.power_sharp hk hu hi hn h₁ h₂,?_⟩
  intro a b r ha hb hl hp hg
  have ht := shift_precision hi hb hl
  have hN : a*k+(b*N-a*k) ≤ b*N := by omega
  have hv := hw.zoom hk hu ha hb hp hN
  have hr' : entry (Residue.zoom a b W) (b*i+a*(k-1)) (k-1) ≠ 0 := by
    rw [entry_zoom a hb]; exact hn
  obtain ⟨V,hV⟩ := hg
  rw [map_mul,map_mul,hV,mul_assoc] at hv
  have hle : r ≤ b*i+a*(k-1) := by
    by_contra! hh
    exact hr' (hv.cancel (by omega)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hh) _))
  rw [← Nat.add_sub_of_le (by omega : r ≤ b*N-a*k)] at hv
  obtain ⟨T,hT,he⟩ := hv.unpad
  let j := b*i+a*(k-1)-r
  have hj : j+r = b*i+a*(k-1) := Nat.sub_add_cancel hle
  have hv' : entry T j (k-1) ≠ 0 := by
    rwa [← entry_pad T j (k-1) r,← he,hj]
  obtain ⟨w,l,D,A,hw',hle',hd,hu',hh',hn'⟩ := hT.pole hk (by omega : j < _) hv'
  have hs' := (hs.centered z).change (by omega) hl hp
  have hv'' := hu'.power_weight hw' hh' (by omega) hn'
    ((hs'.multiple V).centered w) (less_count (shift_excess h₂ hl) hle')
  refine ⟨w,l,hw',hle',hd,?_⟩
  have ht' : (j:ℤ) = b*(i:ℤ)+a*((k:ℤ)-1)-r := by
    rw [eq_sub_iff_add_eq,← Nat.cast_add,hj,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub hk,Nat.cast_one]
  rw [ht',Nat.cast_sub hl,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hv''
  rw [Nat.cast_sub hl,Nat.cast_mul,Nat.cast_mul]
  convert hv'' using 1
  ring

theorem Table.weighted_pole {γ n j l u d L H : ℕ} {S : Plane K}
    (h : Table P Q R m n γ) (t : Table P (G*Q) S m (j+n) γ)
    (hs : Source P Q E F c) (hc : c ≤ (E:ℤ)+F)
    (hE : E+L = m*γ) (hF : F+H = n*γ) (hc' : (γ:ℤ)-c ≤ L)
    (hG : Level (dir 1 γ) G j) (hg : Level (dir b a) G j) (hp : Level (dir b a) P m)
    (hb : 0 < b) (he : u+a = b*γ) (hm : 0 < m)
    (hd : i+d+(m-1)*γ = (j+n)*γ) (hl : l+u*j = b*d+u*(m-1))
    (hc₀ : (b:ℤ)*(γ-c)-u ≤ 0) (hk : u*m ≤ b*L) (h₀ : b*L-u*m = k)
    (hr : entry S i (m-1) ≠ 0) :
    ∃ z s, WeightedPole (reindex (dir b a) (m*(a:ℤ)) 1 P)
      (reindex (dir b a) (j*(a:ℤ)) 1 G) k ((k:ℤ)+l-↑(b*H:ℕ)) z s := by
  have hw := t.tilt hp he (u*j+(l+2*k+1))
  rw [h.tilt_product hG hg he] at hw
  obtain ⟨T,hT,hT'⟩ := hw.unpad
  have hn : entry T l (m-1) ≠ 0 := by
    rw [← entry_pad T l (m-1) (u*j),← hT',hl,entry_zoom u hb,t.reverse_entry hd]
    exact hr
  obtain ⟨hv,hv'⟩ := Residue.tilt h.first hp he
  have hj := (h.source hs hc hE hF).change hc' hk hv
  rw [hv',h₀] at hj
  exact hT.weighted_pole hm (Nat.lt_succ_self _) hn hj hc₀

omit [CharZero K] [IsAlgClosed K] in
theorem WeightedPole.kill (h : WeightedPole P G E t z k)
    (ha : 0 < a) (hb : 0 < b) (hl : a*k ≤ b*E)
    (hp : Bound (inward a b) (center z P) (-((a:ℤ)*k)))
    (hg : x K^r ∣ Residue.zoom a b (center z G))
    (ht : ((b:ℤ)*t-a-r)*k < ↑(b*E-a*k:ℕ)) : False := by
  obtain ⟨_,l,hw,hs,_,hh⟩ := h.descend ha hb hl hp hg
  rcases le_or_gt 0 ((b:ℤ)*t-a-r) with hx|hx
  · exact ht.not_ge (hh.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs) hx))
  exact (mul_neg_of_neg_of_pos hx (Int.natCast_pos.mpr hw)).not_ge ((Int.natCast_nonneg _).trans hh)

omit [CharZero K] [IsAlgClosed K] in
theorem WeightedPole.exclude_equal (h : WeightedPole P G E t z k)
    (he : 0 < E) (ht : t*k = E) (hg : (border G).eval z = 0) : False := by
  have hk := h.pos
  have hle : k ≤ E := by
    have hpos := pos_of_mul_pos_left (ht.symm ▸ Int.natCast_pos.mpr he) (Int.natCast_nonneg k)
    have := mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) (Int.natCast_nonneg k)
    omega
  apply h.kill (by decide : 0 < 1) (by decide : 0 < 1) (by omega)
    (by simpa using h.sharp he ht) (zoom_factor hg)
  rw [one_mul,one_mul,Nat.cast_sub hle,Nat.cast_one,one_mul,sub_mul,sub_mul,ht]
  omega

end J2.Residue
