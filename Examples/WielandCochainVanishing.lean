module
import HigherToposTheory.Chapter7.WielandCochainVanishing
open HigherToposTheory.WielandUnstableSquares TensorResolution
example {M : UnstableModule} (R : Resolution M) (B : ℕ)
    (hb : ∀ k, B < k → Subsingleton (M.grade k)) (s : ℕ)
    (f : (R.P (s+1)).Hom (positivePolynomialTensor (single (s+1))))
    (h : ∀ k x, f.map k ((R.d (s+1)).map k x) = 0) :
    ∃ g : (R.P s).Hom (positivePolynomialTensor (single (s+1))),
      ∀ k x, g.map k ((R.d s).map k x) = f.map k x :=
  R.single_boundary hb (s+1) 0 f h
example (R : Resolution (single 3))
    (f : (R.P 0).Hom (positivePolynomialTensor (single 0)))
    (h : ∀ k x, f.map k ((R.d 0).map k x) = 0) : ∀ k x, f.map k x = 0 :=
  R.single_boundary (single_above 3) 0 0 f h
