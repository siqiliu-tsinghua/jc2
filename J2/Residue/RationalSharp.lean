module

public import J2.Residue.RationalWeight

/-! # Equality in the residue inequality for powers of the denominator -/

@[expose] public section
noncomputable section
namespace J2.Residue
open MvPolynomial

variable {K : Type*} [Field K] {P Q R B G : Plane K} {E F i k N m : ℕ} {c : ℤ}

theorem Piece.rational_sharp [CharZero K] [IsAlgClosed K] (h : Piece P Q B R k N)
    (hk : 0 < k) (he : border B = Polynomial.X^k) (hi : i+2*E < N)
    (hr : entry R i (k-1) ≠ 0) (hj : RationalSource P Q E F c) (hc : c*k ≤ E)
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
  have hj' := hj.change hs hk hc hle hw
  have hc' := shift_excess hc hle
  obtain ⟨z,l,U,W,hl,hk',hz,h'',he',hr''⟩ := h'.pole hk hi' hr'
  have hwt := h''.rational_weight hl he' hN hr'' (hj'.centered z) (less_count hc' hk')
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

theorem RationalSource.multiply (h : RationalSource P Q E F c) (G : Plane K) :
    RationalSource P (G*Q) E F c := by
  obtain ⟨U,p,D,hp,hp',he,V,L,q,hq,hl,hv⟩ := h
  exact ⟨U,p,D,hp,hp',he,V,L,q,dvd_mul_of_dvd_right hq _,hl,hv⟩

theorem zoom_factor {z : K} (h : (border G).eval z = 0) :
    x K^1 ∣ zoom 1 1 (center z G) := by
  have hw : Bound (inward 1 1) (center z G) (-↑(1:ℕ)) := by
    intro d hd
    rw [wt_inward]
    by_contra! hl
    have he : d = idx 0 0 := by
      ext j
      fin_cases j <;> simp <;> omega
    subst d
    apply MvPolynomial.mem_support_iff.mp hd
    rw [← border_coeff,Polynomial.coeff_zero_eq_eval_zero,border_center,
      Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,zero_add,h]
  rw [zoom_eq hw]
  exact dvd_mul_right _ _

variable [CharZero K] [IsAlgClosed K]

/-- At equality the multiplier vanishes at the selected pole. The first
integral zoom then supplies the extra factor needed for strictness. -/
theorem Piece.kill_factor (h : Piece P (G*Q) B R m N) (hm : 0 < m)
    (hi : i+2*E < N) (hs : RationalSource P Q E F c) (hc : c ≤ 0)
    (hl : E+i ≤ F+1)
    (hr : ∀ z : K, (border P).rootMultiplicity z ≤ E ∧
      ((border P).rootMultiplicity z = E → (border G).eval z = 0)) :
    entry R i (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,k,U,W,hk,_,hz,hw,hu,hn'⟩ := h.pole hm (by omega : i < N) hn
  have h₀ := (hr z).1
  rw [hz] at h₀
  have h₁ := (hs.multiply G).centered z
  have h₂ : c*k ≤ E := (mul_nonpos_of_nonpos_of_nonneg hc
    (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _)
  have hv := hw.rational_weight hk hu hi hn' h₁ h₂
  have hle : ((E:ℤ)+i-F)*k ≤ 1*(k:ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  rw [one_mul] at hle
  have he : E = k := by omega
  subst he
  have ht := hw.rational_sharp hk hu hi hn' h₁ h₂ hk (by omega)
  have hb : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (center z P) (-((↑(1:ℕ):ℤ)*E)) := by
    simpa using ht
  have hw' := hw.zoom hk hu (by decide : 0 < 1) (by decide : 0 < 1) hb
    (show 1*E+(i+E) ≤ 1*N by omega)
  have hj := (hs.centered z).change (hw.starts hk hu (by omega)) hk h₂ le_rfl hb
  simp only [one_mul,tsub_self,Nat.cast_one] at hw' hj
  have hq := hj.regular (by omega) (hw'.degree hk (by omega))
  have hdiv : x K^(1+F) ∣ Residue.zoom 1 1 (center z (G*Q)) := by
    rw [map_mul,map_mul,pow_add]
    exact mul_dvd_mul (zoom_factor ((hr z).2 hz)) hq
  have he := hw'.cancel (show 1*i+1*(E-1) < i+E by omega)
    ((pow_dvd_pow _ (by omega : 1*i+1*(E-1)+1 ≤ 1+F)).trans hdiv)
  rw [entry_zoom 1 (by decide : 0 < 1)] at he
  exact hn' he

end J2.Residue
