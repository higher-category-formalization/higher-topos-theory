module

public import HigherToposTheory.Chapter3.EnrichedModel.BaseWeakTests
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

@[expose] public section

open CategoryTheory Limits ConcreteCategory MorphismProperty HomotopicalAlgebra

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

variable {V : Type u} [Category.{w} V] [ModelCategory V]

local notation "QQ" => MorphismProperty.Q (weakEquivalences V)

local instance : LocallySmall.{w} (weakEquivalences V).Localization :=
  locallySmall_of_isLocalization QQ

abbrev localizedHom (X Y : V) := (QQ).obj X ⟶ (QQ).obj Y

def smallLocalizedHom (X Y : V) : Type w := Shrink (localizedHom X Y)

def shrinkLocalizedHom (X Y : V) : localizedHom X Y ≃ smallLocalizedHom X Y :=
  equivShrink _

def localizedPoints (X : V) : V ⥤ Type w where
  obj Y := smallLocalizedHom X Y
  map {Y Z} f := ↾fun x ↦ shrinkLocalizedHom X Z
    ((shrinkLocalizedHom X Y).symm x ≫ (QQ).map f)
  map_id _ := by ext x; simp
  map_comp f g := by ext x; simp

/-- A fixed good cylinder suffices to witness every localized equality
between maps from a cofibrant object to a fibrant object. -/
theorem exists_fixedCylinderHomotopy {X Y : V} [IsCofibrant X] [IsFibrant Y]
    (P : Cylinder X) [P.IsGood] {f g : X ⟶ Y} (e : (QQ).map f = (QQ).map g) :
    Nonempty (P.LeftHomotopy f g) := by
  have he := (LeftHomotopyRel.iff_map_eq QQ _ _).2 e
  obtain ⟨P', hP', ⟨h⟩⟩ := he.exists_very_good_cylinder
  let sq : CommSq P'.i P.i P'.π P.π := ⟨by
    apply coprod.hom_ext <;> simp⟩
  refine ⟨⟨sq.lift ≫ h.h, ?_, ?_⟩⟩
  · calc
      P.i₀ ≫ sq.lift ≫ h.h = coprod.inl ≫ P.i ≫ sq.lift ≫ h.h :=
        (Precylinder.inl_i_assoc P.toPrecylinder _).symm
      _ = f := by rw [CommSq.fac_left_assoc, Precylinder.inl_i_assoc, h.h₀]
  · calc
      P.i₁ ≫ sq.lift ≫ h.h = coprod.inr ≫ P.i ≫ sq.lift ≫ h.h :=
        (Precylinder.inr_i_assoc P.toPrecylinder _).symm
      _ = g := by rw [CommSq.fac_left_assoc, Precylinder.inr_i_assoc, h.h₁]

variable (d : FunctorialFactorizationData (trivialCofibrations V) (fibrations V))

theorem localizedRepresentative {X Y : V} [IsCofibrant X] (x : localizedHom X Y) :
    ∃ f : X ⟶ (replacement d).obj Y, (QQ).map f = x ≫ (QQ).map ((toReplacement d).app Y) := by
  let : IsFibrant ((replacement d).obj Y) := replacement_fibrant d Y
  exact map_surjective_of_isLocalization QQ X ((replacement d).obj Y) _

theorem localizedRepresentative_natural {X Y Z : V}
    {x : localizedHom X Y} {f : X ⟶ (replacement d).obj Y}
    (hf : (QQ).map f = x ≫ (QQ).map ((toReplacement d).app Y)) (g : Y ⟶ Z) :
    (QQ).map (f ≫ (replacement d).map g) =
      (x ≫ (QQ).map g) ≫ (QQ).map ((toReplacement d).app Z) := by
  have he := ((toReplacement d).naturality g).symm
  change (toReplacement d).app Y ≫ (replacement d).map g =
    g ≫ (toReplacement d).app Z at he
  rw [Functor.map_comp, hf, Category.assoc, ← Functor.map_comp, he, Functor.map_comp,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The maps tested here are the actual maps in the model localization.
A representative factors through one stage and its two homotopy
endpoints agree at a common later stage. -/
theorem localizedPoints_accessible {κ : Cardinal.{w}} [Fact κ.IsRegular]
    [d.Z.IsCardinalAccessible κ] (X : V) [IsCofibrant X]
    [IsCardinalPresentable X κ] (P : Cylinder X) [P.IsGood]
    [IsCardinalPresentable P.I κ] : (localizedPoints X).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    let : (arrowToTerminal (V := V)).IsCardinalAccessible κ := arrowToTerminal_accessible
    let R := replacement d
    let η := toReplacement d
    let : R.IsCardinalAccessible κ := inferInstance
    let : PreservesColimitsOfShape J R :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible R κ J
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
    let hR := isColimitOfPreserves R hc
    have cancel (Y : V) {a b : localizedHom X Y}
        (e : a ≫ (QQ).map (η.app Y) = b ≫ (QQ).map (η.app Y)) : a = b := by
      let hn := toReplacement_weakEquivalence d Y
      let : IsIso ((QQ).map (η.app Y)) := Localization.inverts QQ _
        (η.app Y) ((weakEquivalence_iff _).1 hn)
      exact (cancel_mono _).1 e
    apply Types.FilteredColimit.isColimitOf'
    · intro x
      let y := (shrinkLocalizedHom X c.pt).symm x
      obtain ⟨f, hf⟩ := localizedRepresentative d y
      obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hR f
      let hW := toReplacement_weakEquivalence d (D.obj j)
      let : IsIso ((QQ).map (η.app (D.obj j))) := by
        exact Localization.inverts QQ _ (η.app (D.obj j)) ((weakEquivalence_iff _).1 hW)
      let zj : localizedHom X (D.obj j) := (QQ).map g ≫ inv ((QQ).map (η.app (D.obj j)))
      have hz : (QQ).map g = zj ≫ (QQ).map (η.app (D.obj j)) := by simp [zj]
      refine ⟨j, shrinkLocalizedHom _ _ zj, ?_⟩
      apply (shrinkLocalizedHom X c.pt).symm.injective
      change y = (shrinkLocalizedHom X c.pt).symm (shrinkLocalizedHom X c.pt
        ((shrinkLocalizedHom X (D.obj j)).symm (shrinkLocalizedHom _ _ zj) ≫
          (QQ).map (c.ι.app j)))
      simp only [Equiv.symm_apply_apply]
      exact cancel c.pt (hf.symm.trans ((congrArg (QQ).map hg).symm.trans
        (localizedRepresentative_natural d hz (c.ι.app j))))
    · intro j x y e
      let a := (shrinkLocalizedHom X (D.obj j)).symm x
      let b := (shrinkLocalizedHom X (D.obj j)).symm y
      obtain ⟨f, hf⟩ := localizedRepresentative d a
      obtain ⟨g, hg⟩ := localizedRepresentative d b
      have eh : a ≫ (QQ).map (c.ι.app j) = b ≫ (QQ).map (c.ι.app j) :=
        (shrinkLocalizedHom X c.pt).injective e
      have ef : (QQ).map (f ≫ R.map (c.ι.app j)) = (QQ).map (g ≫ R.map (c.ι.app j)) := by
        rw [localizedRepresentative_natural d hf, localizedRepresentative_natural d hg, eh]
      let : IsFibrant (R.obj c.pt) := replacement_fibrant d c.pt
      obtain ⟨h⟩ := exists_fixedCylinderHomotopy (Y := R.obj c.pt) P ef
      obtain ⟨k, h', hk⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hR h.h
      change h' ≫ R.map (c.ι.app k) = h.h at hk
      have e₀ : (P.i₀ ≫ h') ≫ R.map (c.ι.app k) = f ≫ R.map (c.ι.app j) := by
        rw [Category.assoc, hk, h.h₀]
      obtain ⟨l, kl, jl, hl⟩ := IsCardinalPresentable.exists_eq_of_isColimit κ hR _ _ e₀
      change (P.i₀ ≫ h') ≫ R.map (D.map kl) = f ≫ R.map (D.map jl) at hl
      have move {i : J} (s : i ⟶ l) : R.map (D.map s) ≫ R.map (c.ι.app l) =
          R.map (c.ι.app i) := (R.map_comp _ _).symm.trans (congrArg R.map (c.w s))
      have e₁ : ((P.i₁ ≫ h') ≫ R.map (D.map kl)) ≫ R.map (c.ι.app l) =
          (g ≫ R.map (D.map jl)) ≫ R.map (c.ι.app l) := by
        rw [Category.assoc (P.i₁ ≫ h'), Category.assoc g, move kl, move jl,
          Category.assoc, hk, h.h₁]
      obtain ⟨m, lm, hm⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hR _ _ e₁
      change ((P.i₁ ≫ h') ≫ R.map (D.map kl)) ≫ R.map (D.map lm) =
        (g ≫ R.map (D.map jl)) ≫ R.map (D.map lm) at hm
      let : IsFibrant (R.obj (D.obj m)) := replacement_fibrant d _
      have e' : (QQ).map (f ≫ R.map (D.map (jl ≫ lm))) =
          (QQ).map (g ≫ R.map (D.map (jl ≫ lm))) := by
        apply (LeftHomotopyRel.iff_map_eq QQ _ _).1
        refine ⟨P, ⟨⟨h' ≫ R.map (D.map kl) ≫ R.map (D.map lm), ?_, ?_⟩⟩⟩
        · rw [D.map_comp, R.map_comp, ← Category.assoc, ← Category.assoc, hl, Category.assoc]
        · rw [D.map_comp, R.map_comp, ← Category.assoc, ← Category.assoc, hm, Category.assoc]
      rw [localizedRepresentative_natural d hf, localizedRepresentative_natural d hg] at e'
      exact ⟨m, jl ≫ lm, congrArg (shrinkLocalizedHom X (D.obj m)) (cancel _ e')⟩

end

end HigherToposTheory.EnrichedModel
