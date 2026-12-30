module

public import HigherToposTheory.Chapter6.LocalModelStructure.ProjectivePresheafComparison
public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
public import HigherToposTheory.Chapter5.BifibrantCollageUniverse
public import HigherToposTheory.Chapter4.ModelStructureChange
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence

/-!
# Simplicial presheaves as strict enriched diagrams

For an ordinary small category `C`, a simplicial presheaf `P : Cᵒᵖ ⥤ SSet` is the same as a
strict simplicially enriched diagram on the discrete simplicial category `presheafIndex C`, and the
mapping spaces `Map(P, F)_n = Hom(P ⊗ Δ[n], F)` of `diagramSimplicialEnrichment` are the strict
diagram homs: an `n`-simplex of either is a family of maps `P(c) ⊗ Δ[n] ⟶ F(c)` natural in `c`.
This file makes the identification an isomorphism of simplicially enriched categories, and deduces
an isomorphism of coherent nerves of full subcategories.

* `presheafToStrict`, `strictToPresheaf`: the inverse enriched functors
  (`presheafToStrict_comp_strictToPresheaf`, `strictToPresheaf_comp_presheafToStrict`).
* `component_presheafToStrict_map`, `component_presheafToStrict_forget_map`: on vertices the
  comparison keeps the components of a natural transformation.
* `presheafStrictNerveIso`: the coherent nerves of corresponding full subcategories are isomorphic.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.EnrichedFunctorCategory
open scoped Simplicial SimplicialSelfEnrichment

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Helpers

theorem strictCmp_ihom_comp_app {X Y Z : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (a : ((ihom X).obj Y).obj n) (b : ((ihom Y).obj Z).obj n) (m : SimplexCategoryᵒᵖ)
    (g : n ⟶ m) (x : X.obj m) :
    (((eComp SSet.{u} X Y Z).app n (a, b)).app m g) x = (b.app m g) (a.app m g x) := by
  with_unfolding_all rfl

theorem strictCmp_ihom_id_app {X : SSet.{u}} {n : SimplexCategoryᵒᵖ} (m : SimplexCategoryᵒᵖ)
    (g : n ⟶ m) (x : X.obj m) :
    (((eId SSet.{u} X).app n PUnit.unit).app m g) x = x := by
  with_unfolding_all rfl

theorem strictCmp_ihom_map_app {X Y : SSet.{u}} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (a : (EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X Y).obj n)
    (k : SimplexCategoryᵒᵖ) (g : m ⟶ k) :
    ((EnrichedCategory.Hom (V := SSet.{u}) (C := SSet.{u}) X Y).map θ a).app k g =
      a.app k (θ ≫ g) := rfl

/-- The unique map from `⦋0⦌` in `SimplexCategoryᵒᵖ`. -/
abbrev strictCmpToZero (m : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ m :=
  (SimplexCategory.const m.unop ⦋0⦌ 0).op

theorem strictCmpToZero_comp {m k : SimplexCategoryᵒᵖ} (θ : m ⟶ k) :
    strictCmpToZero m ≫ θ = strictCmpToZero k := by
  apply Quiver.Hom.unop_inj
  exact SimplexCategory.eq_const_to_zero _

end Helpers

variable (C : Type u) [SmallCategory C]

attribute [local instance] diagramSimplicialEnrichment

/-- A simplicial presheaf as a strict enriched diagram on `presheafIndex C`. -/
def presheafObj (P : Cᵒᵖ ⥤ SSet.{u}) : EnrichedFunctor SSet.{u} (presheafIndex C) SSet.{u} where
  obj c := P.obj c
  map c d :=
    { app n := TypeCat.ofHom fun f ↦
        (Functor.HomObj.ofNatTrans (P.map (show (show Cᵒᵖ from c) ⟶ (show Cᵒᵖ from d) from f)) :
          ((ihom (P.obj c)).obj (P.obj d)).obj n)
      naturality n m θ := by
        apply ConcreteCategory.hom_ext; intro f
        apply Functor.HomObj.ext; funext k g
        change (P.map ((c ⟶[SSet.{u}] d).map θ f)).app k = (P.map f).app k
        rw [discreteSimplicialHom_restrict (C := Cat.of Cᵒᵖ)] }
  map_id c := by
    ext n u
    apply Functor.HomObj.ext; funext k g; ext x
    refine (congrArg (fun φ : P.obj c ⟶ P.obj c ↦ φ.app k x) (P.map_id c)).trans ?_
    exact (strictCmp_ihom_id_app k g x).symm
  map_comp c d e := by
    ext n ⟨f, g⟩
    apply Functor.HomObj.ext; funext k h; ext x
    refine (congrArg (fun φ : P.obj c ⟶ P.obj e ↦ φ.app k x) (P.map_comp _ _)).trans ?_
    exact (strictCmp_ihom_comp_app (n := n) (Functor.HomObj.ofNatTrans (P.map f))
      (Functor.HomObj.ofNatTrans (P.map g)) k h x).symm

/-- The value of a strict diagram on a hom simplex only depends on the underlying arrow. -/
theorem strictMap_app (G : EnrichedFunctor SSet.{u} (presheafIndex C) SSet.{u})
    {c d : presheafIndex C} {m : SimplexCategoryᵒᵖ} (f : (c ⟶[SSet.{u}] d).obj m)
    (k : SimplexCategoryᵒᵖ) (g : m ⟶ k) :
    ((G.map c d).app m f).app k g =
      ((G.map c d).app (op ⦋0⦌) f).app k (strictCmpToZero k) := by
  have h := ConcreteCategory.congr_hom ((G.map c d).naturality (strictCmpToZero m)) f
  change (G.map c d).app m ((c ⟶[SSet.{u}] d).map (strictCmpToZero m) f) = _ at h
  rw [discreteSimplicialHom_restrict (C := Cat.of Cᵒᵖ)] at h
  rw [h]
  change ((G.map c d).app (op ⦋0⦌) f).app k (strictCmpToZero m ≫ g) = _
  rw [strictCmpToZero_comp]

/-- A strict enriched diagram on `presheafIndex C` as a simplicial presheaf. -/
def strictObj (G : EnrichedFunctor SSet.{u} (presheafIndex C) SSet.{u}) : Cᵒᵖ ⥤ SSet.{u} where
  obj c := G.obj c
  map {c d} f :=
    { app m := ((G.map c d).app (op ⦋0⦌) f).app m (strictCmpToZero m)
      naturality m k θ := by
        have := ((G.map c d).app (op ⦋0⦌) f).naturality θ (strictCmpToZero m)
        convert this using 3
        exact (strictCmpToZero_comp θ).symm }
  map_id c := by
    ext m x
    have h := congrArg (fun φ : (𝟙_ SSet.{u}) ⟶ _ ↦
      ((φ.app (op ⦋0⦌) PUnit.unit).app m (strictCmpToZero m)) x) (G.map_id c)
    exact h.trans (strictCmp_ihom_id_app _ _ x)
  map_comp {c d e} f g := by
    ext m x
    have h := congrArg (fun φ : _ ⟶ _ ↦ ((φ.app (op ⦋0⦌) (f, g)).app m (strictCmpToZero m)) x)
      (G.map_comp c d e)
    exact h.trans (strictCmp_ihom_comp_app _ _ _ _ x)

theorem strictObj_presheafObj (P : Cᵒᵖ ⥤ SSet.{u}) : strictObj C (presheafObj C P) = P := rfl

theorem presheafObj_strictObj (G : EnrichedFunctor SSet.{u} (presheafIndex C) SSet.{u}) :
    presheafObj C (strictObj C G) = G := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun c d ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  ext n f
  apply Functor.HomObj.ext; funext k g
  exact (strictMap_app C G f k g).symm

section Homs

variable {C}

/-- An `n`-simplex of `Map(P, F)` as a hom simplex of strict diagrams. -/
def toHomSimplex {P F : Cᵒᵖ ⥤ SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (α : (simplicialPresheafMappingSpace P F).obj n) :
    HomSimplex (presheafObj C P) (presheafObj C F) n where
  app c :=
    { app m g := TypeCat.ofHom fun x ↦ (α.app c).app m (x, SSet.stdSimplex.objEquiv.{u}.symm g.unop)
      naturality {m k} θ g := by
        ext x
        exact ConcreteCategory.congr_hom ((α.app c).naturality θ)
          ((x, SSet.stdSimplex.objEquiv.{u}.symm g.unop) :
            (P.obj c).obj m × (SSet.stdSimplex.obj n.unop).obj m) }
  naturality {m} θ {c d} f := by
    apply Functor.HomObj.ext; funext k g; ext x
    refine (strictCmp_ihom_comp_app _ _ _ _ _).trans
      (Eq.trans ?_ (strictCmp_ihom_comp_app _ _ _ _ _).symm)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f) k)
      ((x, SSet.stdSimplex.objEquiv.{u}.symm (θ ≫ g).unop) :
        (P.obj c).obj k × (SSet.stdSimplex.obj n.unop).obj k)

/-- A hom simplex of strict diagrams as an `n`-simplex of `Map`. -/
def fromHomSimplex {G H : EnrichedFunctor SSet.{u} (presheafIndex C) SSet.{u}}
    {n : SimplexCategoryᵒᵖ} (η : HomSimplex G H n) :
    (simplicialPresheafMappingSpace (strictObj C G) (strictObj C H)).obj n where
  app c :=
    { app m := TypeCat.ofHom fun p ↦ (η.app c).app m (SSet.stdSimplex.objEquiv.{u} p.2).op p.1
      naturality {m k} θ := by
        ext ⟨x, s⟩
        exact ConcreteCategory.congr_hom ((η.app c).naturality θ (SSet.stdSimplex.objEquiv.{u} s).op) x }
  naturality {c d} f := by
    ext m ⟨x, s⟩
    have h := η.naturality (SSet.stdSimplex.objEquiv.{u} s).op
      (show ((show presheafIndex C from c) ⟶[SSet.{u}] (show presheafIndex C from d)).obj m from f)
    have h' := congrArg (fun a : ((ihom (G.obj (show presheafIndex C from c))).obj
      (H.obj (show presheafIndex C from d))).obj m ↦ (a.app m (𝟙 m)) x) h
    simp only [strictCmp_ihom_comp_app] at h'
    rw [strictMap_app C G, strictMap_app C H, strictCmp_ihom_map_app, strictCmp_ihom_map_app,
      Category.comp_id] at h'
    exact h'

theorem fromHomSimplex_toHomSimplex {P F : Cᵒᵖ ⥤ SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (α : (simplicialPresheafMappingSpace P F).obj n) : fromHomSimplex (toHomSimplex α) = α := by
  apply NatTrans.ext; funext c; ext m ⟨x, s⟩
  change (α.app c).app m (x, SSet.stdSimplex.objEquiv.{u}.symm (SSet.stdSimplex.objEquiv.{u} s)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem toHomSimplex_fromHomSimplex_app {G H : EnrichedFunctor SSet.{u} (presheafIndex C) SSet.{u}}
    {n : SimplexCategoryᵒᵖ} (η : HomSimplex G H n) (c : presheafIndex C) :
    (toHomSimplex (fromHomSimplex η)).app c = η.app c := by
  apply Functor.HomObj.ext; funext m g; ext x
  change (η.app c).app m (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm g.unop)).op x = _
  rw [Equiv.apply_symm_apply]
  rfl

variable (C)

/-- The comparison of mapping spaces, into the componentwise strict hom. -/
def toHomMap (P F : Cᵒᵖ ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace P F ⟶ hom (presheafObj C P) (presheafObj C F) where
  app n := TypeCat.ofHom toHomSimplex
  naturality n m θ := by
    apply ConcreteCategory.hom_ext; intro α
    apply HomSimplex.ext; funext c
    apply Functor.HomObj.ext; funext k g; ext x
    rfl

/-- The comparison of mapping spaces, out of the componentwise strict hom. -/
def fromHomMap (G H : EnrichedFunctor SSet.{u} (presheafIndex C) SSet.{u}) :
    hom G H ⟶ simplicialPresheafMappingSpace (strictObj C G) (strictObj C H) where
  app n := TypeCat.ofHom fromHomSimplex
  naturality n m θ := by
    apply ConcreteCategory.hom_ext; intro η
    apply NatTrans.ext; funext c; ext k ⟨x, s⟩
    rfl

theorem toHomMap_fromHomMap (P F : Cᵒᵖ ⥤ SSet.{u}) :
    toHomMap C P F ≫ fromHomMap C (presheafObj C P) (presheafObj C F) = 𝟙 _ := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
  exact fromHomSimplex_toHomSimplex α

theorem fromHomMap_toHomMap_homApp (G H : EnrichedFunctor SSet.{u} (presheafIndex C) SSet.{u})
    (c : presheafIndex C) :
    fromHomMap C G H ≫ toHomMap C (strictObj C G) (strictObj C H) ≫
        homApp (presheafObj C (strictObj C G)) (presheafObj C (strictObj C H)) c =
      homApp G H c := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro η
  exact toHomSimplex_fromHomSimplex_app η c

end Homs

/-- Simplicial presheaves on `C` are strict enriched diagrams on `presheafIndex C`. -/
def presheafToStrict :
    EnrichedFunctor SSet.{u} (Cᵒᵖ ⥤ SSet.{u})
      (EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}) where
  obj P := EnrichedFunctorCategory.of (presheafObj C P)
  map P F := toHomMap C P F ≫ (diagramHomIso (EnrichedFunctorCategory.of (presheafObj C P))
    (EnrichedFunctorCategory.of (presheafObj C F))).inv
  map_id P := by
    rw [← cancel_mono (diagramHomIso _ _).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, diagramId_diagramHomIso]
    apply StrictSimplicialDiagrams.hom_ext; intro c
    ext n u
    apply Functor.HomObj.ext; funext k g; ext x
    exact (strictCmp_ihom_id_app k g x).symm
  map_comp P F G := by
    rw [← cancel_mono (diagramHomIso _ _).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.assoc, diagramComp_diagramHomIso, ← Category.assoc,
      tensorHom_comp_tensorHom, Category.assoc, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id,
      Category.comp_id, Category.comp_id]
    apply StrictSimplicialDiagrams.hom_ext; intro c
    ext n ⟨α, β⟩
    apply Functor.HomObj.ext; funext k g; ext x
    exact (strictCmp_ihom_comp_app (n := n) ((toHomSimplex α).app c) ((toHomSimplex β).app c)
      k g x).symm

/-- Strict enriched diagrams on `presheafIndex C` are simplicial presheaves on `C`. -/
def strictToPresheaf :
    EnrichedFunctor SSet.{u} (EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u})
      (Cᵒᵖ ⥤ SSet.{u}) where
  obj G := strictObj C G.toEnrichedFunctor
  map G H := (diagramHomIso G H).hom ≫ fromHomMap C _ _
  map_id G := by
    rw [diagramId_diagramHomIso_assoc]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro u
    apply NatTrans.ext; funext c; ext m ⟨x, s⟩
    exact strictCmp_ihom_id_app (n := n) m (SSet.stdSimplex.objEquiv.{u} s).op x
  map_comp G H K := by
    rw [diagramComp_diagramHomIso_assoc, ← tensorHom_comp_tensorHom, Category.assoc]
    congr 1
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨η, μ⟩
    apply NatTrans.ext; funext c; ext m ⟨x, s⟩
    exact strictCmp_ihom_comp_app _ _ _ _ x

theorem presheafToStrict_comp_strictToPresheaf :
    (presheafToStrict C).comp SSet.{u} (strictToPresheaf C) = EnrichedFunctor.id SSet.{u} _ := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun P F ↦ ?_
  rw [eqToHom_refl, Category.comp_id]
  change (toHomMap C P F ≫ (diagramHomIso _ _).inv) ≫ (diagramHomIso _ _).hom ≫ fromHomMap C _ _ =
    𝟙 _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact toHomMap_fromHomMap C P F

theorem diagramEnrichedHomProjection_eqToHom
    {A B G H : EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}}
    (hA : A = G) (hB : B = H) (e : (A ⟶[SSet.{u}] B) = (G ⟶[SSet.{u}] H)) (x : presheafIndex C) :
    eqToHom e ≫ diagramEnrichedHomProjection G.toEnrichedFunctor H.toEnrichedFunctor x =
      diagramEnrichedHomProjection A.toEnrichedFunctor B.toEnrichedFunctor x ≫
        eqToHom (by subst hA hB; rfl) := by
  subst hA hB
  simp

theorem strictToPresheaf_comp_presheafToStrict :
    (strictToPresheaf C).comp SSet.{u} (presheafToStrict C) = EnrichedFunctor.id SSet.{u} _ := by
  refine EnrichedFunctor.ext SSet.{u} (fun G ↦ presheafObj_strictObj C G) fun G H ↦ ?_
  apply diagramEnrichedHom_ext
  intro x
  dsimp only [EnrichedFunctor.id]
  rw [Category.assoc, diagramEnrichedHomProjection_eqToHom C (presheafObj_strictObj C G)
    (presheafObj_strictObj C H), eqToHom_refl, Category.comp_id]
  change (((diagramHomIso G H).hom ≫ fromHomMap C _ _) ≫ toHomMap C _ _ ≫
    (diagramHomIso _ _).inv) ≫ diagramEnrichedHomProjection _ _ x = _
  rw [← diagramHomIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine (congrArg ((diagramHomIso G H).hom ≫ ·) (fromHomMap_toHomMap_homApp C G H x)).trans ?_
  exact (diagramHomIso_hom_app G H x).trans (Category.id_comp _).symm

section Components

variable {C}

/-- On vertices, the comparison keeps the components of a natural transformation. -/
theorem component_presheafToStrict_map {P F : Cᵒᵖ ⥤ SSet.{u}} (f : P ⟶ F) (c : presheafIndex C) :
    component ((eHomEquiv SSet.{u}).symm (eHomEquiv SSet.{u} f ≫ (presheafToStrict C).map P F) :
      (presheafToStrict C).obj P ⟶ (presheafToStrict C).obj F) c = f.app c := by
  apply (eHomEquiv SSet.{u} (C := SSet.{u})).injective
  rw [← diagram_eHomEquiv_π, Equiv.apply_symm_apply]
  change (eHomEquiv SSet.{u} f ≫ toHomMap C P F ≫ (diagramHomIso _ _).inv) ≫
    diagramEnrichedHomProjection _ _ c = _
  rw [← diagramHomIso_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro v
  apply Functor.HomObj.ext; funext m g; ext x
  with_unfolding_all rfl

/-- The same statement for the underlying functor on `ForgetEnrichment`. -/
theorem component_presheafToStrict_forget_map {P F : Cᵒᵖ ⥤ SSet.{u}}
    (f : ForgetEnrichment.of SSet.{u} P ⟶ ForgetEnrichment.of SSet.{u} F) (c : presheafIndex C) :
    component ((ForgetEnrichment.equivFunctor SSet.{u} _).map ((presheafToStrict C).forget.map f)) c =
      ((ForgetEnrichment.equivFunctor SSet.{u} _).map f).app c := by
  have h : ForgetEnrichment.homTo SSet.{u} f =
      eHomEquiv SSet.{u} ((ForgetEnrichment.equivFunctor SSet.{u} _).map f) :=
    (Equiv.apply_symm_apply _ _).symm
  refine Eq.trans ?_ (component_presheafToStrict_map ((ForgetEnrichment.equivFunctor SSet.{u} _).map f) c)
  change component ((eHomEquiv SSet.{u}).symm
    (ForgetEnrichment.homTo SSet.{u} f ≫ (presheafToStrict C).map P F)) c = _
  rw [h]
  rfl

end Components

section Nerves

theorem EnrichedFunctor.map_eq_eqToHom_of_eq_id {A : Type*} [EnrichedCategory SSet.{u} A]
    {K : EnrichedFunctor SSet.{u} A A} (h : K = EnrichedFunctor.id SSet.{u} A) (X Y : A) :
    K.map X Y = eqToHom (by subst h; rfl) := by
  subst h
  exact (eqToHom_refl _ _).symm

theorem EnrichedFunctor.comp_id' {A B : Type*} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] (K : EnrichedFunctor SSet.{u} A B) :
    K.comp SSet.{u} (EnrichedFunctor.id SSet.{u} B) = K :=
  EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun X Y ↦ by
    simp only [EnrichedFunctor.comp_map, EnrichedFunctor.id_map, eqToHom_refl, Category.comp_id]

variable (P : (Cᵒᵖ ⥤ SSet.{u}) → Prop)
  (Q : ObjectProperty (EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}))
  (h : ∀ F, P F ↔ Q ((presheafToStrict C).obj F))

/-- The comparison restricted to corresponding full subcategories. -/
def presheafToStrictFull :
    EnrichedFunctor SSet.{u} (SplitUniverseQuillen.FullSubcategory P) Q.FullSubcategory where
  obj x := ⟨(presheafToStrict C).obj x.val, (h x.val).1 x.property⟩
  map x y := (presheafToStrict C).map x.val y.val
  map_id x := (presheafToStrict C).map_id x.val
  map_comp x y z := (presheafToStrict C).map_comp x.val y.val z.val

include h in
theorem strictToPresheaf_full_mem (y : Q.FullSubcategory) : P ((strictToPresheaf C).obj y.obj) := by
  refine (h _).2 ?_
  have e : (presheafToStrict C).obj ((strictToPresheaf C).obj y.obj) = y.obj :=
    congrArg (fun K ↦ EnrichedFunctor.obj K y.obj) (strictToPresheaf_comp_presheafToStrict C)
  rw [e]
  exact y.property

/-- The inverse comparison restricted to corresponding full subcategories. -/
def strictToPresheafFull :
    EnrichedFunctor SSet.{u} Q.FullSubcategory (SplitUniverseQuillen.FullSubcategory P) where
  obj y := ⟨(strictToPresheaf C).obj y.obj, strictToPresheaf_full_mem C P Q h y⟩
  map x y := (strictToPresheaf C).map x.obj y.obj
  map_id x := (strictToPresheaf C).map_id x.obj
  map_comp x y z := (strictToPresheaf C).map_comp x.obj y.obj z.obj

theorem presheafToStrictFull_comp :
    (presheafToStrictFull C P Q h).comp SSet.{u} (strictToPresheafFull C P Q h) =
      EnrichedFunctor.id SSet.{u} _ := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  change ((presheafToStrict C).comp SSet.{u} (strictToPresheaf C)).map x.val y.val ≫ _ = 𝟙 _
  rw [EnrichedFunctor.map_eq_eqToHom_of_eq_id (presheafToStrict_comp_strictToPresheaf C)]
  simp only [eqToHom_refl]
  rfl

theorem strictToPresheafFull_comp :
    (strictToPresheafFull C P Q h).comp SSet.{u} (presheafToStrictFull C P Q h) =
      EnrichedFunctor.id SSet.{u} _ := by
  have e := strictToPresheaf_comp_presheafToStrict C
  refine EnrichedFunctor.ext SSet.{u}
    (fun y ↦ ObjectProperty.FullSubcategory.ext (congrArg (fun K ↦ EnrichedFunctor.obj K y.obj) e))
    fun x y ↦ ?_
  change ((strictToPresheaf C).comp SSet.{u} (presheafToStrict C)).map x.obj y.obj ≫ _ = 𝟙 _
  rw [EnrichedFunctor.map_eq_eqToHom_of_eq_id e]
  simp

/-- The coherent nerves of corresponding full subcategories of simplicial presheaves and of
strict diagrams are isomorphic, by postcomposition with the comparison. -/
def presheafStrictNerveIso :
    SimplicialNerve (ForgetEnrichment SSet.{u} (SplitUniverseQuillen.FullSubcategory P)) ≅
      enrichedNerve Q.FullSubcategory where
  hom := ModelStructureChange.enrichedNerveMap (presheafToStrictFull C P Q h)
  inv := ModelStructureChange.enrichedNerveMap (strictToPresheafFull C P Q h)
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    change (s.comp SSet.{u} _).comp SSet.{u} _ = s
    rw [HigherToposTheory.EnrichedFunctor.comp_assoc, presheafToStrictFull_comp]
    exact EnrichedFunctor.comp_id' _
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    change (s.comp SSet.{u} _).comp SSet.{u} _ = s
    rw [HigherToposTheory.EnrichedFunctor.comp_assoc, strictToPresheafFull_comp]
    exact EnrichedFunctor.comp_id' _

theorem presheafStrictNerveIso_hom :
    (presheafStrictNerveIso C P Q h).hom =
      ModelStructureChange.enrichedNerveMap (presheafToStrictFull C P Q h) := rfl

theorem presheafStrictNerveIso_hom_app (n : SimplexCategoryᵒᵖ)
    (s : (SimplicialNerve (ForgetEnrichment SSet.{u} (SplitUniverseQuillen.FullSubcategory P))).obj n) :
    (presheafStrictNerveIso C P Q h).hom.app n s = s.comp SSet.{u} (presheafToStrictFull C P Q h) :=
  rfl

end Nerves

end

end HigherToposTheory.LocalModelStructure
