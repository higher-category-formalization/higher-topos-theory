module

public import HigherToposTheory.Chapter7.WielandPrimitiveSpread
public import HigherToposTheory.Chapter7.WielandPrimitiveSection

/-!
# Transferring a primitive to normalized simplex chains

Spreading a primitive from the universal simplex gives a map on ordinary chains.
Its boundary factors through normalization, but the primitive itself need not
vanish on degenerate simplices. Precomposing with the natural section of the
normalization map gives a natural primitive with the required boundary.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive

open Exchange

/-- A primitive for the value of a natural family on the universal `i`-simplex
yields a natural primitive for the whole family in input degree `i`. -/
theorem liftAt {i a b : ℕ}
    (z : ∀ m, (K.obj m).X i ⟶ (T m).X a)
    (hn : ∀ {m l} (f : m ⟶ l), (K.map f).f i ≫ z l = z m ≫ (Tmap f).f a)
    (y : R ⟶ (T ⦋i⦌).X b) (hy : y ≫ (T ⦋i⦌).d b a = gen i ≫ z ⦋i⦌) :
    ∃ h : ∀ m, (K.obj m).X i ⟶ (T m).X b,
      (∀ {m l} (f : m ⟶ l), (K.map f).f i ≫ h l = h m ≫ (Tmap f).f b) ∧
      ∀ m, h m ≫ (T m).d b a = z m := by
  refine ⟨fun m => ((Δm m).fromNormalizedChainComplex R).f i ≫ spread y m, ?_, ?_⟩
  · intro m l f
    have e := congrArg (fun g => HomologicalComplex.Hom.f g i)
      (section_natural (stdSimplex.map f))
    change (K.map f).f i ≫ _ = ((Δm m).fromNormalizedChainComplex R).f i ≫
      (chainComplexMap (stdSimplex.map f) R).f i at e
    erw [← Category.assoc, e, Category.assoc, spreadNat, ← Category.assoc _ (spread y m)]
  · intro m
    have e : spread y m ≫ (T m).d b a = ((Δm m).toNormalizedChainComplex R).f i ≫ z m := by
      apply chainComplex_hom_ext
      intro x
      erw [← Category.assoc, leg, Category.assoc, (Tmap _).comm, ← Category.assoc, hy,
        Category.assoc, ← hn, ← Category.assoc, ← Category.assoc ((Δm m).ιChainComplex x),
        ιChainComplex_toNormalizedChainComplex_f]
      congr 1
      unfold gen
      have e := ι_normalizedChainComplexMap_f (stdSimplex.map (stdSimplex.objEquiv x)) R
        (n := i) (stdSimplex.objEquiv.symm (𝟙 ⦋i⦌))
      refine e.trans ?_
      apply congrArg (fun u : (Δm m) _⦋i⦌ => (Δm m).ιNormalizedChainComplex (R := R) u)
      apply stdSimplex.objEquiv.injective
      exact Category.id_comp (stdSimplex.objEquiv x)
    erw [Category.assoc, e, ← Category.assoc _ (((Δm m).toNormalizedChainComplex R).f i),
      fromNormalizedChainComplex_f_toNormalizedChainComplex_f, Category.id_comp]

end HigherToposTheory.WielandTower.FourOp.Primitive
