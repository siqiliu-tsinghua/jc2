module

public import J2.Eightfold.MotherRows

/-! # Bézout identities for the two possible relative angular labels -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {R : Polynomial K} {k y s t d : K}

/-- For equal labels the two quartics at k = -1 are coprime. For unequal
labels we first obtain a linear equation in k by reducing the two quartics
modulo 25 k² + 293 k + 25. -/
theorem incompatible (h₁ : first k y = 0) (h₂ : second k y = 0)
    (h : (k+1)*(25*k^2+293*k+25) = 0) : False := by
  rcases mul_eq_zero.mp h with h₃|h₃
  · have hn : (307348163541221040 : K) = 0 := by
      unfold first at h₁
      unfold second at h₂
      linear_combination
        (-1328731974713*y^3 + 5115677822268*y^2 + 1009394813544*y - 5824890080100)*h₁ +
        (2555253797525*y^3 - 15189937192716*y^2 + 19336876217256*y + 1450464591528)*h₂ +
        (k*(37669551483113550*y^4 - 312250664033888580*y^3 + 852700396533935040*y^2 -
        816370737331050720*y + 27492235481522700) + 15147544511728200*y^6 -
        191646109392875280*y^5 + 943445889357967710*y^4 - 2274530478235551900*y^3 +
        2801134215281263680*y^2 - 1720112597388974880*y + 740878173371529900)*h₃
    norm_num at hn
  · have hn : (70359210381661840217064441753*k + 153416100403037685837008259315 : K) = 0 := by
      unfold first at h₁
      unfold second at h₂
      linear_combination
        (-744810746604080760368050*k*y^3 + 3687556725089936402268500*k*y^2 -
        4111937944926003511616050*k*y + 338957340733098826454625*k -
        8663667168078840919207921*y^3 + 42912987595257302528549570*y^2 -
        47941245218847679909641106*y + 3806203672954556545037730)*h₁ +
        (1432328358854001462246250*k*y^3 - 8666435665026255092147600*k*y^2 +
        14283580977723583032744250*k*y - 5296340602207499517842100*k +
        16660898400151617152322925*y^3 - 100808999657809388231908622*y^2 +
        166220979970909243051515610*y - 61746604273541450833676412)*h₂ +
        (k*(844615386649027582257368700*y^4 - 7090722012572863695599488920*y^3 +
        20906236860977628899198558280*y^2 - 24901531049462645544005894400*y +
        8801511447183636282481657935) + 339633700451460826727830800*y^6 -
        4333033582024402857881341920*y^5 + 21887349521798348068603795530*y^4 -
        55577953991728291587398658360*y^3 + 74456789498349666003398832120*y^2 -
        50379705149892627404899261440*y + 15489004384128047777500524021)*h₃
    let a : K := 70359210381661840217064441753
    let b : K := 153416100403037685837008259315
    change a*k+b = 0 at hn
    have ht : 25*b^2-293*a*b+25*a^2 = 0 := by
      linear_combination a^2*h₃-(25*a*k+293*a-25*b)*hn
    norm_num [a,b] at ht

theorem impossible (hd : R.natDegree = 8) (he : clockOp (X^2-1) (quad s t) R = C d)
    (hp : (quad s t).eval 1 ≠ 0)
    (ho : Angle.Opposite ((quad s t).eval 1) ((quad s t).eval (-1))) : False := by
  let w := t+1
  have ht : t = w-1 := by simp [w]
  have h₁ : (quad s t).eval 1 = w+s := by simp [quad,w]; ring
  have h₂ : (quad s t).eval (-1) = w-s := by simp [quad,w]; ring
  rw [h₁] at hp
  rw [h₁,h₂] at ho
  unfold Angle.Opposite at ho
  have hw : w ≠ 0 := by
    intro hz
    rw [hz,zero_add] at hp
    rw [hz] at ho
    apply mul_ne_zero (by norm_num : (800:K) ≠ 0) (pow_ne_zero 6 hp)
    linear_combination ho
  have hs : s ≠ 0 := by
    rintro rfl
    apply mul_ne_zero (by norm_num : (800:K) ≠ 0) (pow_ne_zero 6 hw)
    linear_combination ho
  obtain ⟨c,hc⟩ : ∃ c : K, s = c*w := ⟨s/w,(div_mul_cancel₀ _ hw).symm⟩
  have hc' := left_ne_zero_of_mul (hc ▸ hs : c*w ≠ 0)
  obtain ⟨h₃,h₄⟩ := equations hd he hc' hw hc ht
  refine incompatible h₃ h₄ ?_
  apply mul_left_cancel₀ (pow_ne_zero 6 hw)
  rw [hc] at ho
  linear_combination ho/32

end J2.Eightfold.Mother
