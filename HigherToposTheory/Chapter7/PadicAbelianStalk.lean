module

public import HigherToposTheory.Chapter7.PadicAbelianSheaves
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# The abelian stalk of the ordinary Wieland site

The native filtered colimit of the finite-stage abelian groups of a sheaf
recovers the existing underlying set stalk. The translations induce additive
automorphisms of this colimit. This supplies the inverse of the fixed-point
abelian sheaf functor in HTT Warning 7.2.2.31 (April 2017, printed p.736 /
PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopRep ContRepresentation

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]
variable (F : Sheaf (wielandTopology p) AddCommGrpCat.{0})

/-- The actual diagram of the finite-stage abelian groups along the projections. -/
abbrev abelianStalkDiagram : ℕ ⥤ AddCommGrpCat.{0} where
  obj n := F.obj.obj (op ⟨n⟩)
  map f := F.obj.map (proj (p := p) (leOfHom f)).op
  map_id n := by rw [proj_rfl, op_id, F.obj.map_id]
  map_comp f g := by rw [← proj_comp (leOfHom g) (leOfHom f), op_comp, F.obj.map_comp]

/-- The actual Mathlib abelian group colimit defining the stalk. -/
abbrev abelianStalk : AddCommGrpCat.{0} := colimit (abelianStalkDiagram F)

/-- The original set-valued sheaf obtained by forgetting the additive structure. -/
abbrev underlyingSetSheaf : Sheaf (wielandTopology p) (Type 0) :=
  (sheafCompose (wielandTopology p) (forget AddCommGrpCat.{0})).obj F

/-- The set stalk of the original sheaf gives a cocone on the forgotten
finite-stage abelian group diagram. -/
def abelianStalkSetCocone : Cocone (abelianStalkDiagram F ⋙ forget AddCommGrpCat.{0}) where
  pt := Stalk p (underlyingSetSheaf F)
  ι :=
    { app n := TypeCat.ofHom (stalkMk p (underlyingSetSheaf F) n)
      naturality := by
        intro n m f
        ext x
        exact stalkMk_proj p (underlyingSetSheaf F) (leOfHom f) x }

/-- The set stalk is a genuine filtered colimit of the underlying finite stages. -/
def isColimit_abelianStalkSetCocone : IsColimit (abelianStalkSetCocone F) := by
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨n, y⟩
    exact ⟨n, y, rfl⟩
  · intro i x y h
    refine ⟨i, 𝟙 i, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    exact stalkMk_injective p (underlyingSetSheaf F) i h

/-- Forgetful preservation of filtered colimits identifies the underlying actual
abelian colimit with the original set stalk. -/
def abelianStalkSetIso : (forget AddCommGrpCat.{0}).obj (abelianStalk F) ≅
    Stalk p (underlyingSetSheaf F) :=
  (isColimitOfPreserves (forget AddCommGrpCat.{0}) (colimit.isColimit (abelianStalkDiagram F))).coconePointUniqueUpToIso (isColimit_abelianStalkSetCocone F)

/-- On the genuine colimit inclusions this identification is the original stalk map. -/
@[simp]
theorem abelianStalkSetIso_hom_ι (n : ℕ) (x : (abelianStalkDiagram F).obj n) :
    (abelianStalkSetIso F).hom (colimit.ι (abelianStalkDiagram F) n x) =
      stalkMk p (underlyingSetSheaf F) n x := by
  exact ConcreteCategory.congr_hom
    ((isColimitOfPreserves (forget AddCommGrpCat.{0}) (colimit.isColimit (abelianStalkDiagram F))).comp_coconePointUniqueUpToIso_hom (isColimit_abelianStalkSetCocone F) n) x

/-- Each element in the actual abelian colimit has a finite-stage representative. -/
theorem exists_abelianStalk_ι (x : abelianStalk F) :
    ∃ n, ∃ y : (abelianStalkDiagram F).obj n, colimit.ι (abelianStalkDiagram F) n y = x := by
  let e := abelianStalkSetIso F
  have h : ∃ n, ∃ y : (abelianStalkDiagram F).obj n,
      stalkMk p (underlyingSetSheaf F) n y = e.hom x :=
    Quotient.inductionOn (e.hom x) (fun ⟨n, y⟩ => ⟨n, y, rfl⟩)
  obtain ⟨n, y, hy⟩ := h
  refine ⟨n, y, e.toEquiv.injective ?_⟩
  exact (abelianStalkSetIso_hom_ι F n y).trans hy

/-- Finite translations commute with the original projection restrictions. -/
theorem abelianStalkTranslation_natural (g : ℤ_[p]) {n m : ℕ} (h : n ≤ m) :
    F.obj.map (proj (p := p) h).op ≫
        F.obj.map (translate (p := p) m (PadicInt.toZModPow m g)).op =
      F.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op ≫
        F.obj.map (proj (p := p) h).op := by
  rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, translate_comp_proj]
  have hc := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := p) n m h) g
  change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n)) (PadicInt.toZModPow m g) =
    PadicInt.toZModPow n g at hc
  rw [hc]

/-- The translations act on the actual abelian colimit by its universal property. -/
def abelianStalkTranslation (g : ℤ_[p]) : abelianStalk F ⟶ abelianStalk F :=
  colimit.desc (abelianStalkDiagram F)
    { pt := abelianStalk F
      ι :=
        { app n := F.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op ≫
            colimit.ι (abelianStalkDiagram F) n
          naturality := by
            intro n m f
            change F.obj.map (proj (p := p) (leOfHom f)).op ≫
                F.obj.map (translate (p := p) m (PadicInt.toZModPow m g)).op ≫
                colimit.ι (abelianStalkDiagram F) m = _
            rw [← Category.assoc, abelianStalkTranslation_natural, Category.assoc]
            change _ ≫ (abelianStalkDiagram F).map f ≫ colimit.ι (abelianStalkDiagram F) m = _
            rw [colimit.w]
            simp } }

/-- The actual additive colimit map agrees with the translations on every stage. -/
@[reassoc (attr := simp)]
theorem abelianStalkTranslation_ι (g : ℤ_[p]) (n : ℕ) :
    colimit.ι (abelianStalkDiagram F) n ≫ abelianStalkTranslation F g =
      F.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op ≫
        colimit.ι (abelianStalkDiagram F) n :=
  colimit.ι_desc _ _

@[simp]
theorem abelianStalkTranslation_zero : abelianStalkTranslation F 0 = 𝟙 _ := by
  apply colimit.hom_ext
  intro n
  rw [abelianStalkTranslation_ι, map_zero, translate_zero, op_id, F.obj.map_id,
    Category.id_comp, Category.comp_id]

/-- The additive translation maps satisfy the group action law. -/
theorem abelianStalkTranslation_add (g h : ℤ_[p]) :
    abelianStalkTranslation F (g + h) =
      abelianStalkTranslation F h ≫ abelianStalkTranslation F g := by
  apply colimit.hom_ext
  intro n
  rw [abelianStalkTranslation_ι, abelianStalkTranslation_ι_assoc,
    abelianStalkTranslation_ι, ← F.obj.map_comp_assoc, ← op_comp, translate_comp, map_add]

/-- The additive colimit action is the original set stalk action under the
underlying-set colimit comparison. -/
theorem abelianStalkSetIso_translation (g : ℤ_[p]) (x : abelianStalk F) :
    (abelianStalkSetIso F).hom (abelianStalkTranslation F g x) =
      stalkVAdd p (underlyingSetSheaf F) g ((abelianStalkSetIso F).hom x) := by
  obtain ⟨n, y, rfl⟩ := exists_abelianStalk_ι F x
  rw [abelianStalkSetIso_hom_ι]
  have hy := ConcreteCategory.congr_hom (abelianStalkTranslation_ι F g n) y
  change abelianStalkTranslation F g (colimit.ι (abelianStalkDiagram F) n y) =
    colimit.ι (abelianStalkDiagram F) n (F.obj.map (translate (p := p) n (PadicInt.toZModPow n g)).op y) at hy
  rw [hy, abelianStalkSetIso_hom_ι]
  rfl

/-- The abelian stalk with the discrete topology and the actual translation
automorphisms as its integral representation. -/
def abelianStalkTopRep : TopRep.{0} ℤ (PG p) := by
  let : TopologicalSpace (abelianStalk F) := ⊥
  let : DiscreteTopology (abelianStalk F) := ⟨rfl⟩
  let : IsTopologicalAddGroup (abelianStalk F) := inferInstance
  let : ContinuousSMul ℤ (abelianStalk F) := ⟨continuous_of_discreteTopology⟩
  refine TopRep.of (ContRepresentation.ofMonoidHom {
    toFun g := ⟨(abelianStalkTranslation F g.toAdd).hom.toIntLinearMap,
      continuous_of_discreteTopology⟩
    map_one' := by
      ext x
      change abelianStalkTranslation F 0 x = x
      rw [abelianStalkTranslation_zero]
      rfl
    map_mul' g h := by
      ext x
      change abelianStalkTranslation F (g.toAdd + h.toAdd) x =
        abelianStalkTranslation F g.toAdd (abelianStalkTranslation F h.toAdd x)
      exact ConcreteCategory.congr_hom (abelianStalkTranslation_add F g.toAdd h.toAdd) x })

/-- The representation's action is precisely the actual additive colimit map. -/
@[simp]
theorem abelianStalkTopRep_apply (g : ℤ_[p]) (x : abelianStalk F) :
    (abelianStalkTopRep F).ρ (Multiplicative.ofAdd g) x = abelianStalkTranslation F g x := rfl

/-- The genuine abelian stalk is an object of the small discrete integral
coefficient category. Continuity of each orbit follows from a finite-stage
representative and continuous finite reduction. -/
def abelianStalkDiscreteIntegralRep : DiscreteIntegralRep p := by
  refine ⟨abelianStalkTopRep F, ⟨rfl⟩, ?_⟩
  intro x
  change Continuous (fun g : ℤ_[p] => (abelianStalkTopRep F).ρ (Multiplicative.ofAdd g) x)
  obtain ⟨n, y, rfl⟩ := exists_abelianStalk_ι F x
  let : TopologicalSpace (abelianStalk F) := (abelianStalkTopRep F).hV3
  let : TopologicalSpace (ZMod (p ^ n)) := ⊥
  let : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
  have hc := (continuous_of_discreteTopology
    (f := fun a : ZMod (p ^ n) => colimit.ι (abelianStalkDiagram F) n
      (F.obj.map (translate (p := p) n a).op y))).comp (continuous_padicReduction (p := p) n)
  refine hc.congr ?_
  intro g
  rw [abelianStalkTopRep_apply]
  exact (ConcreteCategory.congr_hom (abelianStalkTranslation_ι F g n) y).symm

/-- Under the existing set-stalk comparison the reconstructed representation
has precisely the original continuous set action. -/
def abelianStalkUnderlyingSetIso :
    discreteIntegralUnderlyingSet (abelianStalkDiscreteIntegralRep F) ≅
      sheafToContinuousZpSetObj p (underlyingSetSheaf F) :=
  ContinuousZpSet.isoOfBijective
    { toFun := (abelianStalkSetIso F).hom
      map_vadd' := fun g x => abelianStalkSetIso_translation F g x }
    (abelianStalkSetIso F).toEquiv.bijective

set_option backward.isDefEq.respectTransparency false in
/-- The actual unit: a section at a finite level maps additively to the native
colimit, where the level kernel fixes it. -/
def abelianStalkUnit : F ⟶ (discreteIntegralToAbelianSheaf p).obj (abelianStalkDiscreteIntegralRep F) :=
  ⟨{
    app n := AddCommGrpCat.ofHom {
      toFun x := ⟨colimit.ι (abelianStalkDiagram F) n.unop.level x, by
        apply (mem_kernelFixedSubmodule_iff (abelianStalkTopRep F) n.unop.level _).2
        intro g hg
        rw [abelianStalkTopRep_apply]
        have he := ConcreteCategory.congr_hom (abelianStalkTranslation_ι F g n.unop.level) x
        rw [hg, translate_zero, op_id, F.obj.map_id, Category.id_comp] at he
        exact he⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
    naturality := by
      intro n m f
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      change colimit.ι (abelianStalkDiagram F) m.unop.level (F.obj.map f x) =
        abelianStalkTranslation F ((f.unop.toFun 0).val : ℤ_[p])
          (colimit.ι (abelianStalkDiagram F) n.unop.level x)
      apply (abelianStalkSetIso F).toEquiv.injective
      change (abelianStalkSetIso F).hom
          (colimit.ι (abelianStalkDiagram F) m.unop.level (F.obj.map f x)) =
        (abelianStalkSetIso F).hom (abelianStalkTranslation F ((f.unop.toFun 0).val : ℤ_[p])
          (colimit.ι (abelianStalkDiagram F) n.unop.level x))
      rw [abelianStalkSetIso_hom_ι, abelianStalkSetIso_translation, abelianStalkSetIso_hom_ι]
      have he := ConcreteCategory.congr_hom ((unitComponentHom p (underlyingSetSheaf F)).hom.naturality f) x
      exact congrArg Subtype.val he }⟩

/-- The unit sends a finite section to its genuine abelian colimit inclusion. -/
@[simp]
theorem abelianStalkUnit_app_val (n : (WielandObj p)ᵒᵖ) (x : F.obj.obj n) :
    ((abelianStalkUnit F).hom.app n x).val =
      colimit.ι (abelianStalkDiagram F) n.unop.level x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each component of the actual abelian unit is bijective by the existing
set-sheaf unit and the equivariant identification of the two stalks. -/
theorem abelianStalkUnit_app_bijective (n : (WielandObj p)ᵒᵖ) :
    Function.Bijective ((abelianStalkUnit F).hom.app n) := by
  constructor
  · intro x y h
    apply stalkMk_injective p (underlyingSetSheaf F) n.unop.level
    have he := congrArg Subtype.val h
    change colimit.ι (abelianStalkDiagram F) n.unop.level x =
      colimit.ι (abelianStalkDiagram F) n.unop.level y at he
    have h' := congrArg (abelianStalkSetIso F).hom he
    change (abelianStalkSetIso F).hom (colimit.ι (abelianStalkDiagram F) n.unop.level x) =
      (abelianStalkSetIso F).hom (colimit.ι (abelianStalkDiagram F) n.unop.level y) at h'
    rw [abelianStalkSetIso_hom_ι, abelianStalkSetIso_hom_ι] at h'
    exact h'
  · intro y
    let s : ((continuousZpSetToSheaf p).obj (sheafToContinuousZpSetObj p (underlyingSetSheaf F))).obj.obj n :=
      ⟨(abelianStalkSetIso F).hom y.val, fun g hg => by
        change stalkVAdd p (underlyingSetSheaf F) g ((abelianStalkSetIso F).hom y.val) =
          (abelianStalkSetIso F).hom y.val
        rw [← abelianStalkSetIso_translation]
        have hy := (mem_kernelFixedSubmodule_iff (abelianStalkTopRep F) n.unop.level _).1 y.property g hg
        rw [abelianStalkTopRep_apply] at hy
        rw [hy]⟩
    obtain ⟨x, hx⟩ := (unitComponent_bijective p (underlyingSetSheaf F) n).2 s
    refine ⟨x, Subtype.ext ?_⟩
    apply (abelianStalkSetIso F).toEquiv.injective
    change (abelianStalkSetIso F).hom (colimit.ι (abelianStalkDiagram F) n.unop.level x) =
      (abelianStalkSetIso F).hom y.val
    rw [abelianStalkSetIso_hom_ι]
    exact congrArg Subtype.val hx

/-- The actual abelian sheaf reconstructed from its abelian stalk is isomorphic
to the original abelian sheaf. -/
def abelianStalkUnitIso :
    F ≅ (discreteIntegralToAbelianSheaf p).obj (abelianStalkDiscreteIntegralRep F) := by
  have : IsIso (abelianStalkUnit F).hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    exact (ConcreteCategory.isIso_iff_bijective _).2 (abelianStalkUnit_app_bijective F n)
  exact (fullyFaithfulSheafToPresheaf (wielandTopology p) AddCommGrpCat).preimageIso
    (asIso (abelianStalkUnit F).hom)

/-- Every actual abelian sheaf comes from a small discrete integral coefficient
representation. -/
instance discreteIntegralToAbelianSheaf_essSurj (p : ℕ) [Fact p.Prime] :
    (discreteIntegralToAbelianSheaf p).EssSurj where
  mem_essImage F := ⟨abelianStalkDiscreteIntegralRep F, ⟨(abelianStalkUnitIso F).symm⟩⟩

instance discreteIntegralToAbelianSheaf_isEquivalence (p : ℕ) [Fact p.Prime] :
    (discreteIntegralToAbelianSheaf p).IsEquivalence where

/-- The explicit inverse whose objects are native abelian stalks. On morphisms
it takes the unique coefficient morphism compatible with the actual abelian unit. -/
def abelianSheafToDiscreteIntegralRep (p : ℕ) [Fact p.Prime] :
    Sheaf (wielandTopology p) AddCommGrpCat.{0} ⥤ DiscreteIntegralRep p where
  obj := abelianStalkDiscreteIntegralRep
  map {F G} f := (discreteIntegralToAbelianSheaf p).preimage
    ((abelianStalkUnitIso F).inv ≫ f ≫ (abelianStalkUnitIso G).hom)
  map_id F := by
    apply (discreteIntegralToAbelianSheaf p).map_injective
    simp
  map_comp f g := by
    apply (discreteIntegralToAbelianSheaf p).map_injective
    simp [Category.assoc]

/-- The actual fixed-point functor is an equivalence between small discrete
integral representations of the p-adic group and abelian sheaves on the
ordinary Wieland site, with the above abelian stalk as inverse. -/
def discreteIntegralRepEquivAbelianSheaf (p : ℕ) [Fact p.Prime] :
    DiscreteIntegralRep p ≌ Sheaf (wielandTopology p) AddCommGrpCat.{0} :=
  CategoryTheory.Equivalence.mk (discreteIntegralToAbelianSheaf p)
    (abelianSheafToDiscreteIntegralRep p)
    (NatIso.ofComponents (fun A => (discreteIntegralToAbelianSheaf p).preimageIso
      (abelianStalkUnitIso ((discreteIntegralToAbelianSheaf p).obj A))) (by
        intro A B f
        apply (discreteIntegralToAbelianSheaf p).map_injective
        simp [abelianSheafToDiscreteIntegralRep]))
    (NatIso.ofComponents (fun F => (abelianStalkUnitIso F).symm) (by
      intro F G f
      simp [abelianSheafToDiscreteIntegralRep, Category.assoc]))

end HigherToposTheory.WielandProfiniteSite
