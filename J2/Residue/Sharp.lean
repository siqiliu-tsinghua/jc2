module

public import J2.Residue.Reverse

/-!
# Equality in the residue estimate

A pole achieving equality cannot lose a branch before the terminal
slope. The first integral step is therefore always available.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Residue

variable {K : Type*} [Field K] {P Q R B : Plane K} {E F i k N m n a b u γ : ℕ} {c : ℤ}

theorem Piece.power_sharp [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : PowerSource P Q E F c) (hc : c*k ≤ E)
    (hE : 0 < E) (hh : ((E:ℤ)+i-F)*k = E) :
    Bound (inward 1 1) P (-(k:ℤ)) := by
  have hs := h.starts hk he (by omega)
  have h₁ : k ≤ E := by
    have ht : 0 < (E:ℤ)+i-F := pos_of_mul_pos_left
      (hh.symm ▸ Int.natCast_pos.mpr hE) (Int.natCast_nonneg k)
    have := mul_le_mul_of_nonneg_right (show 1 ≤ (E:ℤ)+i-F by omega) (Int.natCast_nonneg k)
    omega
  obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := slope hs hk hE
  suffices b ≤ a by
    simpa using weaken hw hb (u := 1) (v := 1) (by omega)
  rcases hle.eq_or_lt with heq|hlt
  · exact Nat.le_of_mul_le_mul_right (heq.symm ▸ Nat.mul_le_mul_left b h₁) hk
  obtain ⟨hcop,hwide⟩ := ht hlt
  have hN := shift_precision hi hb hle
  have hi' : b*i+a*(k-1) < b*N-a*k := by omega
  have h₁' := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
  have h' := h.zoom hk he ha hb hw (show a*k+(b*N-a*k) ≤ b*N by omega)
  have hr' : entry (Residue.zoom a b R) (b*i+a*(k-1)) (k-1) ≠ 0 := by
    rw [entry_zoom a hb]; exact hr
  have hj' := hj.change (by simpa using less_count hc hk) hle hw
  have hc' := shift_excess hc hle
  obtain ⟨z,l,U,W,hl,hk',hz,h'',he',hr''⟩ := h'.pole hk hi' hr'
  have hwt := h''.power_weight hl he' hN hr'' (hj'.centered z) (less_count hc' hk')
  have heq : ((↑(b*E-a*k:ℕ):ℤ)+↑(b*i+a*(k-1):ℕ)-↑(b*F:ℕ))*k = ↑(b*E-a*k:ℕ) := by
    rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,Nat.cast_mul]
    linear_combination (b:ℤ) * hh
  have htpos := pos_of_mul_pos_left (heq.symm ▸ Int.natCast_pos.mpr (Nat.sub_pos_of_lt hlt))
    (Int.natCast_nonneg k)
  have heql : l = k := hk'.antisymm (Int.ofNat_le.mp
    (le_of_mul_le_mul_left (heq.le.trans hwt) htpos))
  rw [heql] at hz
  rw [integer_of_full hs hk ha hb hcop hwide hw hz]
  exact ha

theorem Piece.sharp [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : Source P Q E F c) (hc : c*k ≤ E)
    (hE : 0 < E) (hh : ((E:ℤ)+i-F)*k = E) :
    Bound (inward 1 1) P (-(k:ℤ)) :=
  h.power_sharp hk he hi hr hj.single hc hE hh

theorem tilt (hp : Level (dir 1 γ) P m) (h : Level (dir b a) P m)
    (he : u+a = b*γ) :
    Bound (inward u b) (invert γ m P) (-((u:ℤ)*m)) ∧
      reindex (inward u b) (-((u:ℤ)*m)) 1 (invert γ m P) =
        reindex (dir b a) (m*(a:ℤ)) 1 P := by
  have he' : (u:ℤ)+a = b*(γ:ℤ) := by exact_mod_cast he
  have wt' (d : Exponent) (hd : d ∈ P.support) :
      -((u:ℤ)*m) - wt (inward u b) (idx (m*↑γ-wt (dir 1 γ) d).toNat (d 1)) =
        m*(a:ℤ) - wt (dir b a) d := by
    have hh := hp _ hd
    rw [dir_one] at hh
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hh),
      wt_dir,wt_dir]
    linear_combination ((d 1:ℤ)-m)*he'
  constructor
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := reindex_hit hd
    exact sub_nonneg.mp (by rw [wt']; exact sub_nonneg.mpr (h _ hv); exact hv)
  · unfold invert
    rw [P.as_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [reindex_monomial,reindex_monomial,reindex_monomial,idx_right,wt' d hd]

theorem Table.tilt (h : Table P Q R m n γ) (hp : Level (dir b a) P m)
    (he : u+a = b*γ) (N : ℕ) :
    Piece (reindex (dir b a) (m*(a:ℤ)) 1 P) (zoom u b (invert γ n Q))
      (reindex (dir b a) (m*(a:ℤ)) 1 P) (zoom u b (invert γ n R)) m N := by
  obtain ⟨hw,he'⟩ := Residue.tilt h.first hp he
  rw [← he']
  obtain ⟨L,hl,hq⟩ := h.div
  apply whole (monic_zoom (h.monic.invert h.first) hw) (low_zoom (reindex_y _ h.low) _ _)
  have heq : invert γ n Q-invert γ n R =
      invert γ m P*reindex (dir 1 γ) ((n-(m:ℤ))*γ) 1 L := by
    unfold invert
    rw [← map_sub,hq,add_sub_cancel_right,← h.first.reindex_mul hl,
      show (m:ℤ)*γ+(n-(m:ℤ))*γ = n*(γ:ℤ) by ring]
  unfold invert at heq hw
  simp only [invert]
  rw [← map_sub,heq,map_mul,← Nat.cast_mul]
  rw [← Nat.cast_mul u m] at hw
  rw [zoom_eq hw]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Select an actual pole that witnesses the nonzero residue after
reversing and changing slope. The precision can be chosen after the slope. -/
theorem Table.power_witness [CharZero K] [IsAlgClosed K] {d : ℕ} (h : Table P Q R m n γ)
    (hm : 0 < m) (hj : PowerSource (invert γ m P) (invert γ n Q) E F c)
    (hc : c*m ≤ E) (hr : entry R i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = n*γ)
    (hb : 0 < b) (hp : Level (dir b a) P m)
    (he : u+a = b*γ) (ht : u*m < b*E) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ (faceCol (dir b a) (m*a) P).rootMultiplicity z = k ∧
      (↑(b*E-u*m:ℕ):ℤ) ≤ ((↑(b*E-u*m:ℕ):ℤ)+↑(b*d+u*(m-1):ℕ)-↑(b*F:ℕ))*k ∧
      (((↑(b*E-u*m:ℕ):ℤ)+↑(b*d+u*(m-1):ℕ)-↑(b*F:ℕ))*k = ↑(b*E-u*m:ℕ) →
        Bound (inward 1 1) (center z (reindex (dir b a) (m*a) 1 P)) (-(k:ℤ))) := by
  let l := b*d+u*(m-1)
  let N := l+2*(b*E-u*m)+1
  have hN : l+2*(b*E-u*m) < N := Nat.lt_succ_self _
  have h' := h.tilt hp he N
  have hr' : entry (zoom u b (invert γ n R)) l (m-1) ≠ 0 := by
    dsimp only [l]
    rw [entry_zoom u hb,h.reverse_entry hd]
    exact hr
  obtain ⟨z,k,U,W,hk,hle,hz,hU,hb',hr''⟩ := h'.pole hm (by omega : l < N) hr'
  have hw := hp
  unfold Level at hw
  rw [dir_one] at hw
  rw [hw.border_reindex] at hz
  obtain ⟨hv,hrv⟩ := Residue.tilt h.first hp he
  have hj' := hj.change (by simpa using less_count hc hm) ht.le hv
  rw [hrv] at hj'
  have hc' := less_count (shift_excess hc ht.le) hle
  exact ⟨z,k,hk,hle,hz,hU.power_weight hk hb' hN hr'' (hj'.centered z) hc',
    hU.power_sharp hk hb' hN hr'' (hj'.centered z) hc' (Nat.sub_pos_of_lt ht)⟩

theorem Table.witness [CharZero K] [IsAlgClosed K] {d : ℕ} (h : Table P Q R m n γ)
    (hm : 0 < m) (hj : Source (invert γ m P) (invert γ n Q) E F c)
    (hc : c*m ≤ E) (hr : entry R i (m-1) ≠ 0) (hd : i+d+(m-1)*γ = n*γ)
    (hb : 0 < b) (hp : Level (dir b a) P m)
    (he : u+a = b*γ) (ht : u*m < b*E) :
    ∃ (z : K) (k : ℕ), 0 < k ∧ k ≤ m ∧ (faceCol (dir b a) (m*a) P).rootMultiplicity z = k ∧
      (↑(b*E-u*m:ℕ):ℤ) ≤ ((↑(b*E-u*m:ℕ):ℤ)+↑(b*d+u*(m-1):ℕ)-↑(b*F:ℕ))*k ∧
      (((↑(b*E-u*m:ℕ):ℤ)+↑(b*d+u*(m-1):ℕ)-↑(b*F:ℕ))*k = ↑(b*E-u*m:ℕ) →
        Bound (inward 1 1) (center z (reindex (dir b a) (m*a) 1 P)) (-(k:ℤ))) :=
  h.power_witness hm hj.single hc hr hd hb hp he ht

end J2.Residue
