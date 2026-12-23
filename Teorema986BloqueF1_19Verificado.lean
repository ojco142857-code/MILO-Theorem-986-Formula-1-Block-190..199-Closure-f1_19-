import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Teorema986BloqueF1_19

namespace CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M

/-!
# Verificación estructural del Teorema #986 (`f1_19`, Sección 8.55)

Motores certificados:
1. `identidades_normas_bloque19`: identidades exactas del punto aislado `k1 = t = m0 = 1`.
2. `raices_mod289_bloque19`: reducción `mod 289 = 17^2` a `K ≡ 61*g` o `228*g (mod 289)`.
3. `correccion_criba_qr_bloque19`: `pasaQR6M (L * L) = true` para todo `L : ℕ` (sin `Nat.sqrt`).
4. `extraccion_bloque_f1_19`: para todo `190 ≤ j < 200`, `gLibre6M (g j) = true` y `114341 ≤ g j ≤ 121361`.
5. `descarte_directo_j195`: certificación del candidato múltiple de `289 = 17^2` en `j = 195`
   (`g(195) = 118201 = 289 * 409`, descartado directamente por `17 ∣ g`).
6. `imposibilidad_solucion_bloque_f1_19`: inexistencia efectiva de solución coprima en `1 ≤ N_* ≤ 6034536`
   para todo `j ∈ 190..199`.
7. `teorema_986_maestro`: síntesis unificada del paquete.
-/

/-- Motor 1: Identidades de normas del punto aislado `k1 = t = m0 = 1`. -/
theorem identidades_normas_bloque19 (K1 L1 g N_star : ℤ)
    (hK : 8 * K1 ^ 2 = g ^ 2 - 289 * N_star)
    (hL : 8 * L1 ^ 2 = 2601 * N_star - g ^ 2) :
    2312 * N_star = 8 * (K1 ^ 2 + L1 ^ 2) ∧ L1 ^ 2 = g ^ 2 - 9 * K1 ^ 2 := by
  refine ⟨by linarith, by linarith⟩

/-- Motor 2: Reducción exacta `mod 289`: `289 ∣ g^2 - 8*K^2` con `17 ∤ g` fuerza
    `K % 289 = (61 * g) % 289 ∨ K % 289 = (228 * g) % 289`. -/
theorem raices_mod289_bloque19 (g K : Nat)
    (hg17 : ¬ (17 ∣ g))
    (hdvd : (289 : ℤ) ∣ ((g : ℤ) ^ 2 - 8 * (K : ℤ) ^ 2)) :
    K % 289 = (61 * g) % 289 ∨ K % 289 = (228 * g) % 289 := by
  have hprod : (289 : ℤ) ∣ 8 * (((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ))) := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨-(q + 103 * (g : ℤ) ^ 2), ?_⟩
    have h8_61 : (8 : ℤ) * 61 ^ 2 = 103 * 289 + 1 := by norm_num
    calc 8 * (((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ)))
        = 8 * (K : ℤ) ^ 2 - (8 * 61 ^ 2) * (g : ℤ) ^ 2 := by ring
      _ = 8 * (K : ℤ) ^ 2 - (103 * 289 + 1) * (g : ℤ) ^ 2 := by rw [h8_61]
      _ = -((g : ℤ) ^ 2 - 8 * (K : ℤ) ^ 2) - 289 * (103 * (g : ℤ) ^ 2) := by ring
      _ = -(289 * q) - 289 * (103 * (g : ℤ) ^ 2) := by rw [hq]
      _ = 289 * -(q + 103 * (g : ℤ) ^ 2) := by ring
  have h289 : (289 : ℤ) ∣ ((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ)) := by
    obtain ⟨m, hm⟩ := hprod
    have h8m : (8 : ℤ) ∣ m :=
      ⟨((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ)) - 36 * m, by linarith⟩
    obtain ⟨r, rfl⟩ := h8m
    exact ⟨r, by linarith⟩
  have hp17 : Nat.Prime 17 := by decide
  have h17_not_both : ¬ ((17 : ℤ) ∣ (K : ℤ) - 61 * (g : ℤ) ∧ (17 : ℤ) ∣ (K : ℤ) + 61 * (g : ℤ)) := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have h122g : (17 : ℤ) ∣ 122 * (g : ℤ) := ⟨v - u, by linarith⟩
    have h17g : (17 : ℤ) ∣ (g : ℤ) := by
      obtain ⟨w, hw⟩ := h122g
      refine ⟨6 * w - 43 * (g : ℤ), ?_⟩
      linarith
    exact hg17 (Int.ofNat_dvd.mp h17g)
  have h17_dvd_prod : (17 : ℤ) ∣ ((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ)) :=
    dvd_trans (by norm_num : (17 : ℤ) ∣ 289) h289
  have h17_or : (17 : ℤ) ∣ (K : ℤ) - 61 * (g : ℤ) ∨ (17 : ℤ) ∣ (K : ℤ) + 61 * (g : ℤ) := by
    have hnat : 17 ∣ (((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ))).natAbs :=
      Int.natCast_dvd.mp h17_dvd_prod
    rw [Int.natAbs_mul] at hnat
    rcases hp17.dvd_mul.mp hnat with h1 | h2
    · exact Or.inl (Int.natCast_dvd.mpr h1)
    · exact Or.inr (Int.natCast_dvd.mpr h2)
  have h289_or : (289 : ℤ) ∣ (K : ℤ) - 61 * (g : ℤ) ∨ (289 : ℤ) ∣ (K : ℤ) + 61 * (g : ℤ) := by
    rcases h17_or with h1 | h2
    · left
      have hnot2 : ¬ (17 : ℤ) ∣ (K : ℤ) + 61 * (g : ℤ) := fun h => h17_not_both ⟨h1, h⟩
      obtain ⟨u, hu⟩ := h1
      have h17u : (17 : ℤ) ∣ u * ((K : ℤ) + 61 * (g : ℤ)) := by
        obtain ⟨q, hq⟩ := h289
        refine ⟨q, ?_⟩
        rw [hu] at hq
        linarith
      have h17u' : (17 : ℤ) ∣ u := by
        have hnat : 17 ∣ (u * ((K : ℤ) + 61 * (g : ℤ))).natAbs := Int.natCast_dvd.mp h17u
        rw [Int.natAbs_mul] at hnat
        rcases hp17.dvd_mul.mp hnat with ha | hb
        · exact Int.natCast_dvd.mpr ha
        · exfalso; exact hnot2 (Int.natCast_dvd.mpr hb)
      obtain ⟨w, rfl⟩ := h17u'
      exact ⟨w, by linarith⟩
    · right
      have hnot1 : ¬ (17 : ℤ) ∣ (K : ℤ) - 61 * (g : ℤ) := fun h => h17_not_both ⟨h, h2⟩
      obtain ⟨v, hv⟩ := h2
      have h17v : (17 : ℤ) ∣ ((K : ℤ) - 61 * (g : ℤ)) * v := by
        obtain ⟨q, hq⟩ := h289
        refine ⟨q, ?_⟩
        rw [hv] at hq
        linarith
      have h17v' : (17 : ℤ) ∣ v := by
        have hnat : 17 ∣ (((K : ℤ) - 61 * (g : ℤ)) * v).natAbs := Int.natCast_dvd.mp h17v
        rw [Int.natAbs_mul] at hnat
        rcases hp17.dvd_mul.mp hnat with ha | hb
        · exfalso; exact hnot1 (Int.natCast_dvd.mpr ha)
        · exact Int.natCast_dvd.mpr hb
      obtain ⟨w, rfl⟩ := h17v'
      exact ⟨w, by linarith⟩
  rcases h289_or with ⟨w, hw⟩ | ⟨w, hw⟩
  · left; omega
  · right; omega

private lemma sq_mod_sound (m : Nat) (hm : 0 < m) (f : Nat → Bool)
    (hmod : ∀ x, f x = f (x % m))
    (hfin : ∀ r : Fin m, f (r.1 * r.1) = true) (L : Nat) :
    f (L * L) = true := by
  rw [hmod (L * L), Nat.mul_mod, ← hmod ((L % m) * (L % m))]
  exact hfin ⟨L % m, Nat.mod_lt L hm⟩

/-- Motor 3: Corrección exacta de la criba cuadrática `pasaQR6M` (sin `Nat.sqrt`). -/
theorem correccion_criba_qr_bloque19 (L : Nat) : pasaQR6M (L * L) = true := by
  have h16 : esSq16 (L * L) = true := sq_mod_sound 16 (by norm_num) esSq16 (fun _ => by simp [esSq16]) (by decide) L
  have h9  : esSq9  (L * L) = true := sq_mod_sound 9  (by norm_num) esSq9  (fun _ => by simp [esSq9])  (by decide) L
  have h5  : esSq5  (L * L) = true := sq_mod_sound 5  (by norm_num) esSq5  (fun _ => by simp [esSq5])  (by decide) L
  have h7  : esSq7  (L * L) = true := sq_mod_sound 7  (by norm_num) esSq7  (fun _ => by simp [esSq7])  (by decide) L
  have h11 : esSq11 (L * L) = true := sq_mod_sound 11 (by norm_num) esSq11 (fun _ => by simp [esSq11]) (by decide) L
  have h13 : esSq13 (L * L) = true := sq_mod_sound 13 (by norm_num) esSq13 (fun _ => by simp [esSq13]) (by decide) L
  have h19 : esSq19 (L * L) = true := sq_mod_sound 19 (by norm_num) esSq19 (fun _ => by simp [esSq19]) (by decide) L
  have h23 : esSq23 (L * L) = true := sq_mod_sound 23 (by norm_num) esSq23 (fun _ => by simp [esSq23]) (by decide) L
  have h29 : esSq29 (L * L) = true := sq_mod_sound 29 (by norm_num) esSq29 (fun _ => by simp [esSq29]) (by decide) L
  have h31 : esSq31 (L * L) = true := sq_mod_sound 31 (by norm_num) esSq31 (fun _ => by simp [esSq31]) (by decide) L
  have h37 : esSq37 (L * L) = true := sq_mod_sound 37 (by norm_num) esSq37 (fun _ => by simp [esSq37]) (by decide) L
  have h41 : esSq41 (L * L) = true := sq_mod_sound 41 (by norm_num) esSq41 (fun _ => by simp [esSq41]) (by decide) L
  have h43 : esSq43 (L * L) = true := sq_mod_sound 43 (by norm_num) esSq43 (fun _ => by simp [esSq43]) (by decide) L
  have h47 : esSq47 (L * L) = true := sq_mod_sound 47 (by norm_num) esSq47 (fun _ => by simp [esSq47]) (by decide) L
  have h53 : esSq53 (L * L) = true := sq_mod_sound 53 (by norm_num) esSq53 (fun _ => by simp [esSq53]) (by decide) L
  simp [pasaQR6M, h16, h9, h5, h7, h11, h13, h19, h23, h29, h31, h37, h41, h43, h47, h53]

private lemma allRange_sound : ∀ n a (f : Nat → Bool),
    allRange a n f = true → ∀ x, a ≤ x → x < a + n → f x = true
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, a, f, h, x, h1, h2 => by
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hax : x = a
    · subst hax; exact h.1
    · exact allRange_sound n (a + 1) f h.2 x (by omega) (by omega)

/-- Motor 4: Extracción de `f1_19`: todo `j ∈ 190..199` cumple `gLibre6M (g j) = true`
    y las cotas exactas `114341 ≤ g j ≤ 121361`. -/
theorem extraccion_bloque_f1_19 (j : Nat) (hj1 : 190 ≤ j) (hj2 : j < 200) :
    let g := (83521 + (2 * j + 1) * (2 * j + 1)) / 2
    gLibre6M g = true ∧ 114341 ≤ g ∧ g ≤ 121361 := by
  refine ⟨allRange_sound 10 190 _ f1_19 j hj1 hj2, ?_, ?_⟩
  · have : 381 * 381 ≤ (2 * j + 1) * (2 * j + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (2 * j + 1) * (2 * j + 1) ≤ 399 * 399 := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- Motor 5: Descarte directo en `j = 195`: `2 * 195 + 1 = 391 = 17 * 23`, luego
    `g(195) = 118201 = 289 * 409`, divisible por `17^2` y excluido inmediatamente por `17 ∤ g`. -/
theorem descarte_directo_j195 :
    2 * 195 + 1 = 17 * 23 ∧
    (83521 + (2 * 195 + 1) * (2 * 195 + 1)) / 2 = 118201 ∧
    118201 = 289 * 409 ∧
    17 ∣ 118201 := by
  decide

/-- Cierre efectivo del bloque `190..199`: ningún `j ∈ 190..199` admite solución coprima
    en `1 ≤ N_* ≤ 6034536` con `17 ∤ g` y `pasaFiltrosN854 N_* = true`. -/
theorem imposibilidad_solucion_bloque_f1_19 (j K L N_star : Nat)
    (hj1 : 190 ≤ j) (hj2 : j < 200)
    (hN1 : 1 ≤ N_star) (hN2 : N_star ≤ 6034536)
    (hF : pasaFiltrosN854 N_star = true)
    (hg17 : ¬ (17 ∣ (83521 + (2 * j + 1) * (2 * j + 1)) / 2))
    (hcop : Nat.Coprime ((83521 + (2 * j + 1) * (2 * j + 1)) / 2) N_star)
    (hK : 8 * (K : ℤ) ^ 2 = ((83521 + (2 * j + 1) * (2 * j + 1)) / 2 : Nat) ^ 2 - 289 * (N_star : ℤ))
    (hL : 8 * (L : ℤ) ^ 2 = 2601 * (N_star : ℤ) - ((83521 + (2 * j + 1) * (2 * j + 1)) / 2 : Nat) ^ 2) :
    False := by
  set g := (83521 + (2 * j + 1) * (2 * j + 1)) / 2
  have hex := extraccion_bloque_f1_19 j hj1 hj2
  have hg_free : gLibre6M g = true := hex.1
  have hg_le : g ≤ 125282 := by omega
  have hg_odd : g % 2 = 1 := by
    have h2 : 83521 + (2 * j + 1) * (2 * j + 1) = 2 * (2 * (20880 + j * j + j) + 1) := by ring
    have hg_eq : g = 2 * (20880 + j * j + j) + 1 := by
      change (83521 + (2 * j + 1) * (2 * j + 1)) / 2 = _
      rw [h2]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [hg_eq]
    omega
  have hg17_mod : g % 17 ≠ 0 := fun h => hg17 (Nat.dvd_of_mod_eq_zero h)
  have hraiz : raizLibre6M g (g * g) 61 = true ∧ raizLibre6M g (g * g) 228 = true := by
    unfold gLibre6M at hg_free
    have hcond : (g % 17 == 0 || g % 2 == 0 || 125282 < g) = false := by
      simp [hg17_mod, hg_odd, show ¬ (125282 < g) by omega]
    rw [hcond] at hg_free
    simpa [Bool.and_eq_true] using hg_free
  have hdvd289 : (289 : ℤ) ∣ ((g : ℤ) ^ 2 - 8 * (K : ℤ) ^ 2) := ⟨(N_star : ℤ), by linarith⟩
  have hmod := raices_mod289_bloque19 g K hg17 hdvd289
  have hL2 : (L : ℤ) ^ 2 = (g : ℤ) ^ 2 - 9 * (K : ℤ) ^ 2 :=
    (identidades_normas_bloque19 K L g N_star hK hL).2
  have h9K2 : 9 * K * K ≤ g * g := by nlinarith
  have hL2_nat : g * g - 9 * K * K = L * L := by zify [h9K2]; linarith
  have hq_lt : K / 289 < 150 := by
    have hK_le : 3 * K ≤ g := by nlinarith
    omega
  have hN_eq : (g * g - 8 * K * K) / 289 = N_star := by
    have h8K2 : 8 * K * K ≤ g * g := by nlinarith
    have hsub : g * g - 8 * K * K = 289 * N_star := by zify [h8K2]; linarith
    rw [hsub]
    exact Nat.mul_div_cancel_left N_star (by norm_num)
  have check_root : ∀ c : Nat, raizLibre6M g (g * g) c = true → K % 289 = (c * g) % 289 → False := by
    intro c hrc hKm
    have hpar : parLibre6M g (g * g) ((c * g) % 289) (K / 289) = true := by
      unfold raizLibre6M at hrc
      simp only [Bool.and_eq_true] at hrc
      by_cases h1 : K / 289 < 50
      · exact allRange_sound 50 0 _ hrc.1.1 (K / 289) (by omega) h1
      · by_cases h2 : K / 289 < 100
        · exact allRange_sound 50 50 _ hrc.1.2 (K / 289) (by omega) h2
        · exact allRange_sound 50 100 _ hrc.2 (K / 289) (by omega) hq_lt
    unfold parLibre6M at hpar
    have hk_eq : (c * g) % 289 + 289 * (K / 289) = K := by omega
    simp only [hk_eq, show ¬ (g * g < 9 * K * K) by omega, ↓reduceIte, hL2_nat,
      correccion_criba_qr_bloque19 L, Bool.not_true, hN_eq,
      show (N_star == 0 || 6034536 < N_star) = false by
        simp [show N_star ≠ 0 by omega, show ¬ (6034536 < N_star) by omega],
      hF, Bool.false_eq_true] at hpar
    have hgcd1 : Nat.gcd g N_star = 1 := hcop.gcd_eq_one
    rw [hgcd1] at hpar
    simp at hpar
  rcases hmod with h1 | h2
  · exact check_root 61 hraiz.1 h1
  · exact check_root 228 hraiz.2 h2

/-- Teorema Maestro unificado del paquete del Teorema #986 (`f1_19`). -/
theorem teorema_986_maestro :
    f1Libre 190 10 = true ∧
    (∀ j, 190 ≤ j → j < 200 →
      gLibre6M ((83521 + (2 * j + 1) * (2 * j + 1)) / 2) = true) ∧
    17 ∣ (83521 + (2 * 195 + 1) * (2 * 195 + 1)) / 2 := by
  exact ⟨f1_19, fun j h1 h2 => (extraccion_bloque_f1_19 j h1 h2).1, by decide⟩

#print axioms f1_19
#print axioms identidades_normas_bloque19
#print axioms raices_mod289_bloque19
#print axioms correccion_criba_qr_bloque19
#print axioms extraccion_bloque_f1_19
#print axioms descarte_directo_j195
#print axioms imposibilidad_solucion_bloque_f1_19
#print axioms teorema_986_maestro

end CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M
