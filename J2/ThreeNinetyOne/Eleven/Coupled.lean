module

public import J2.ThreeNinetyOne.Eleven.Odd

/-! # Coupled conditions on the three tails -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue GD

variable {K : Type*} [Field K] [CharZero K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]} {h d l r w : K[X]}

def error₂ (h d w : K[X]) (u v z J : K) :=
  shifted 7 37 h w - 7*C J*drive₂ h d u v z

def error₃ (h d l : K[X]) (u v z J : K) :=
  shifted 6 31 h l + 6*C J*drive₃ h d u v z

set_option maxHeartbeats 600000 in
theorem System.responses (e : System f g a b p q t s β z J)
    (hh : h.eval 0 ≠ 0) (hf : Agree 55 f (h^4))
    (ha : a = drift 24 4 u v f) (hd : d = drift 6 1 u v h)
    (hw : Agree 18 (-4*h^3*shifted 7 37 h w) (7*C J*corrected₂ f a p u v z))
    (hl : Agree 18 (-4*h^3*shifted 6 31 h l) (6*C J*corrected₃ f a p t u v z)) :
    X^12 ∣ error₂ h d w u v z J ∧ X^12 ∣ error₃ h d l u v z J ∧
    Agree 18 (7*h*error₃ h d l u v z J)
      (-9*drift 12 0 u v (h*error₂ h d w u v z J)) := by
  have hi := hf.lower (by decide : 18 ≤ 55)
  have hj : Agree 18 a (4*h^3*d) := by
    rw [ha,hd,← drift_power]; exact drift_congr hi _ _ _ _
  obtain ⟨h₂,h₃⟩ := any_corrected hi hj hd p t z
  have hw' : Agree 18 (-4*h^3*error₂ h d w u v z J) (14*C J*(p-6*h^2*d^2)) := by
    unfold error₂
    rw [mul_sub]
    convert (hw.trans ((Agree.refl _).mul h₂)).sub
      (Agree.refl (-4*h^3*(7*C J*drive₂ h d u v z))) using 1
    ring
  have hl' : Agree 18 (-4*h^3*error₃ h d l u v z J)
      (18*C J*((t-4*h*d^3)-drift 24 2 u v (p-6*h^2*d^2))) := by
    unfold error₃
    rw [mul_add]
    convert (hl.trans ((Agree.refl _).mul h₃)).add
      (Agree.refl (-4*h^3*(6*C J*drive₃ h d u v z))) using 1
    ring
  have ht := odd_strip hh hd (e.odd_root hh hi hj) hw' hl'
  obtain ⟨hp,hq⟩ := e.power (hi.lower (by decide)) (hj.lower (by decide))
  have hn : (-4*h^3).eval 0 ≠ 0 := by norm_num [hh]
  refine ⟨(xpow_cancel hn).mp ((hw'.lower (by decide)).dvd (dvd_mul_of_dvd_right hp _)),
    (xpow_cancel hn).mp ((hl'.lower (by decide)).dvd (dvd_mul_of_dvd_right ?_ _)),ht⟩
  have hz := drift_congr (show Agree 12 (p-6*h^2*d^2) 0 from by
    unfold Agree; rw [sub_zero]; exact hp) 24 2 u v
  apply dvd_sub hq
  exact hz.dvd (by simp [drift,GD.radial])

structure Coupled (f g h d w l : K[X]) (β z J u v c c' : K) : Prop where
  origin : h.eval 0 = β
  fourth : Agree 55 f (h^4)
  fifth : Agree 49 g (h^5)
  constant : 43*β*u = -1
  change : d = drift 6 1 u v h
  seventh : ∀ j, 1 < j → w.coeff j = -c*(h^7).coeff (37+j)
  sixth : ∀ j, 2 < j → l.coeff j = -c'*(h^6).coeff (31+j)
  two : X^12 ∣ error₂ h d w u v z J
  three : X^12 ∣ error₃ h d l u v z J
  six : Agree 18 (7*h*error₃ h d l u v z J)
    (-9*drift 12 0 u v (h*error₂ h d w u v z J))

theorem System.coupled_with (e : System f g a b p q t s β z J) :
    ∃ (h d w l : K[X]) (u v c c' : K),
      a = drift 24 4 u v f ∧ Coupled f g h d w l β z J u v c c' := by
  obtain ⟨h,hh,hf⟩ := fourth_root 55 (by decide) e.fe e.nz
  obtain ⟨u,v,r,l,hu,ha,hr,hl,he,he',_⟩ := e.sharp
  have hn : h.eval 0 ≠ 0 := by rw [hh]; exact e.nz
  rw [mul_comm _ (X^37),mul_assoc (X^_)] at he
  rw [mul_comm _ (X^31),mul_assoc (X^_)] at he'
  obtain ⟨c,w,hw,hc⟩ := raw_tail hn hf (by decide : 37+18 ≤ 55) hr he
  obtain ⟨c',w',hw',hc'⟩ := raw_tail hn hf (by decide : 31+18 ≤ 55) hl he'
  obtain ⟨h₂,h₃,h₆⟩ := e.responses hn hf ha rfl hw hw'
  exact ⟨h,_,w,w',u,v,c,c',ha,hh,hf,e.fifth hh (hf.lower (by decide)),hu,rfl,
    fun j hj => hc j (by omega),fun j hj => hc' j (by omega),h₂,h₃,h₆⟩

theorem System.coupled (e : System f g a b p q t s β z J) :
    ∃ (h d w l : K[X]) (u v c c' : K), Coupled f g h d w l β z J u v c c' := by
  obtain ⟨h,d,w,l,u,v,c,c',_,hh⟩ := e.coupled_with
  exact ⟨h,d,w,l,u,v,c,c',hh⟩

end J2.ThreeNinetyOne.Eleven
