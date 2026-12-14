module

public import J2.LightJet.Spectral

/-! # The first two rows in the regular chart of a simple root -/

@[expose] public section
noncomputable section
namespace J2.LightJet
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K]
    {P Q U V R S H G : Plane K} {A B D F L M W : Polynomial K}
    {v z J d : K} {i m n N : ℕ} {a D E : ℕ}

omit [CharZero K] in
theorem focus_first (hp : Bound (inward a 1) P (-((a:ℤ)*m))) (ha : 2 ≤ a) :
    (first (Cluster.focus a 1 m P)).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff]
  by_contra hn
  obtain ⟨e,he,hx⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  have hh := Cluster.weight (hp e he)
  rw [← hx,wt_dir,idx_left,idx_right,Nat.cast_one,one_mul,one_mul,mul_comm (j:ℤ)] at hh
  have := mul_le_mul_of_nonneg_left (show (m:ℤ)+1 ≤ j by omega) (Int.natCast_nonneg a)
  rw [mul_add,mul_one] at this
  omega

omit [CharZero K] in
theorem flat (ha : 2 ≤ a) (G : Plane K) : Flat (zoom a 1 G) := by
  refine ⟨by rw [zoom_border (by omega) (by decide),natDegree_C],?_⟩
  have h : Bound (inward a 1) G (-((a:ℤ)*↑(0:ℕ))) := by simpa using nonpos G a 1
  have hh := focus_first h ha
  rw [Cluster.focus,Nat.cast_zero,mul_zero,neg_zero,← zoom_zero] at hh
  omega

omit [CharZero K] in
theorem flat_product (h : x K^2 ∣ G) (Q : Plane K) : Flat (G*Q) := by
  obtain ⟨P,rfl⟩ := h
  rw [mul_assoc]
  simp [Flat,padded]

omit [CharZero K] in
theorem zoom_read (hp : Bound (inward D 1) P (-((D:ℤ)*2)))
    (hq : Bound (inward D 1) Q (-((D:ℤ)*3)))
    (hd : 0 < D) (hn : 2*D+(3*D+2) ≤ N)
    (hv : Value (spectral (2*D) d P) (G*Q) 2 N (2*D+1) v) :
    AtIndex (Cluster.focus D 1 2 P+MvPolynomial.C d)
      (zoom D 1 G * Cluster.focus D 1 3 Q) 2 2 1 v := by
  have hp' := spectral_bound hp (show D*2 ≤ 2*D by omega) d
  have hq' : zoom D 1 (G*Q) = x K^(3*D)*(zoom D 1 G * Cluster.focus D 1 3 Q) := by
    have hh := zoom_eq (show Bound (inward D 1) Q (-(↑(D*3:ℕ):ℤ)) by
      rw [Nat.cast_mul]; exact hq)
    rw [map_mul,hh,Cluster.focus,Nat.cast_mul,mul_comm 3]
    ring
  have hh := hv.zoom_to (a := D) (b := 1) (by decide) hd (by decide) hp' hq'
    (j := 1) (by omega) (M := 2) (by omega)
  rw [spectral_focus (a := D) (m := 2) (E := 2*D) hp (n := 0) (by omega),spectral,pow_zero,mul_one] at hh
  exact hh

omit [CharZero K] in
theorem bracket (hp : Bound (inward D 1) P (-((D:ℤ)*2)))
    (hq : Bound (inward D 1) Q (-((D:ℤ)*3)))
    (hj : localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) P Q = MvPolynomial.C J*x K^n)
    (he : 4*D+3 ≤ n) :
    x K^2 ∣ jac (Cluster.focus D 1 2 P) (Cluster.focus D 1 3 Q) := by
  have hl := inward_source hp hq hj
  rw [show (1:ℤ)*↑(2*D:ℕ)+-((D:ℤ)*2) = 0 by omega,
    show (1:ℤ)*↑(3*D:ℕ)+-((D:ℤ)*3) = 0 by omega,
    show (-((D:ℤ)*2)+-((D:ℤ)*3)+D+1*n).toNat = n-4*D by omega] at hl
  have hc (U V : Plane K) : localJac 0 0 U V = x K*(-jac U V) := by
    simp [localJac,radial,jac]; ring
  rw [hc] at hl
  apply dvd_neg.mp
  apply (mul_dvd_mul_iff_left (MvPolynomial.X_ne_zero (R := K) (0:Fin 2))).mp
  change x K*x K^2 ∣ x K*(-jac _ _)
  rw [← pow_succ',Cluster.focus,Cluster.focus,Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat,hl]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

def Kills (D : ℕ) (G : Plane K) : Prop :=
  ∀ α β T, x K^2 ∣ zoom D 1 (subst (x K) (translate α β T) G)

/-- A single parameter works for all test weights. If two factors of
the weight already vanish at the centre then any parameter works. -/
theorem simple [IsAlgClosed K] (hp : Starts P 2) (hq : Starts Q 3)
    (hj : localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) P Q = MvPolynomial.C J*x K^n)
    (hD : 2 ≤ D) (he : 4*D+3 ≤ n) (hn : 2*D+(3*D+2) ≤ N) :
    ∃ d : K, ∀ {G : Plane K} {v e : K}, e = d ∨ Kills D G →
      Value (spectral (2*D) e P) (G*Q) 2 N (2*D+1) v → v = 0 := by
  have h : Perturbed P Q 2 3 D n :=
    ⟨by decide,by decide,by decide,hp,hq,hj.symm ▸ dvd_mul_left _ _⟩
  obtain ⟨U,V,path,t,hu,hv⟩ := h.reach (A := D) (B := 1) (by omega) (by decide)
    (by omega) (by omega)
  have h₁ : (border (Cluster.focus D 1 2 U)).natDegree = 2 :=
    t.first.column_degree (a := D) (b := 1) (by omega) (by decide) hu
  have h₂ : (border (Cluster.focus D 1 3 V)).natDegree = 3 :=
    t.second.column_degree (a := D) (b := 1) (by omega) (by decide) hv
  have hf : (first (Cluster.focus D 1 2 U)).natDegree ≤ 2 := focus_first hu hD
  obtain ⟨d,hd⟩ := select h₁ h₂ (bracket hu hv (path.keep hj) he)
  obtain ⟨α,β,T,hc⟩ := carry path
  refine ⟨d,?_⟩
  intro G v e ha hw
  have hh := zoom_read hu hv (by omega) hn (hc (by decide) hw)
  refine Cleared.vanish ?_ (by rw [map_add,border_C,natDegree_add_C,h₁]) ?_ hh
  · rcases ha with rfl | ha
    · exact hd.mul (flat hD _)
    exact ⟨0,by rw [mul_zero,sub_zero]; exact flat_product (ha α β T) _⟩
  simpa [first] using hf

end J2.LightJet
