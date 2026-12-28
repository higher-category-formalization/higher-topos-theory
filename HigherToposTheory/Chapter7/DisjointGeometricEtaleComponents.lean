module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleSite
public import HigherToposTheory.Chapter7.ChartComponentCocone
public import HigherToposTheory.Chapter7.SplitHypercoverResolution

/-! The geometric component colimit of an actual étale scheme on the disjoint basis. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]

set_option backward.isDefEq.respectTransparency false in
theorem chart_openImmersion {i : I} {T : (base K).Etale} (f : chart K i ⟶ T) :
    IsOpenImmersion f.left := by
  let h : (@IsOpenImmersion.{u}).HasOfPostcompProperty (@Etale.{u}) :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
      (fun X Y g hg ↦ by
        let : Etale g := hg
        exact inferInstanceAs (IsOpenImmersion (pullback.diagonal g)))
  apply h.of_postcomp f.left T.hom T.prop
  rw [MorphismProperty.Over.w f]
  exact inferInstanceAs (IsOpenImmersion (Sigma.ι (summands K) i))

theorem chart_range {i : I} {T : (base K).Etale} (f : chart K i ⟶ T) :
    Set.range f.left = {f.left (default : summands K i)} := by
  change Set.range (show summands K i → T.left from f.left) = _
  exact Set.range_eq_singleton fun x ↦
    congrArg _ (Subsingleton.elim x (default : summands K i))

abbrev sectionPoint {T : (base K).Etale} (a : ChartSections K T) : T.left :=
  a.2.left (default : summands K a.1)

set_option backward.isDefEq.respectTransparency false in
theorem sectionPoint_injective (T : (base K).Etale) :
    Function.Injective (sectionPoint K (T := T)) := by
  rintro ⟨i, f⟩ ⟨j, g⟩ h
  let g' : summands K j ⟶ T.left := g.left
  have efg : f.left (default : summands K i) = g.left (default : summands K j) := h
  have hrange : Set.range f.left ⊆ Set.range g' := by
    change Set.range f.left ⊆ Set.range g.left
    rw [chart_range K f, chart_range K g, efg]
  let : IsOpenImmersion g' := chart_openImmersion K g
  let l := IsOpenImmersion.lift g' f.left hrange
  have hl : l ≫ g.left = f.left := IsOpenImmersion.lift_fac _ _ _
  have hw := congrArg (fun k ↦ k ≫ T.hom) hl
  rw [Category.assoc, MorphismProperty.Over.w g, MorphismProperty.Over.w f] at hw
  let a : chart K i ⟶ chart K j := MorphismProperty.Over.homMk l hw
  obtain rfl := chart_hom_index K a
  apply congrArg (Sigma.mk i)
  apply MorphismProperty.Over.Hom.ext
  have hid : l = 𝟙 (summands K i) :=
    (cancel_mono (Sigma.ι (summands K) i)).mp (hw.trans (Category.id_comp _).symm)
  let b : summands K i ⟶ T.left := g.left
  exact hl.symm.trans ((congrArg (· ≫ b) hid).trans (Category.id_comp b))

variable [∀ i, IsSepClosed (K i)]

theorem etaleDiscrete (T : (base K).Etale) : DiscreteTopology T.left := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  obtain ⟨i, f, hf⟩ := exists_chart K T x
  let := chart_openImmersion K f
  rw [← hf, ← chart_range K f]
  exact f.left.isOpenEmbedding.isOpen_range

/-- The charts label genuine connected components of the actual scheme. -/
def chartComponentEquiv (T : (base K).Etale) :
    ChartSections K T ≃ ConnectedComponents T.left := by
  letI := etaleDiscrete K T
  refine (Equiv.ofBijective (sectionPoint K (T := T)) ⟨sectionPoint_injective K T, ?_⟩).trans
    (Equiv.ofBijective ConnectedComponents.mk ⟨?_, ConnectedComponents.surjective_coe⟩)
  · intro x
    obtain ⟨i, f, hf⟩ := exists_chart K T x
    exact ⟨⟨i, f⟩, hf⟩
  · intro x y h
    simpa only [connectedComponent_eq_singleton, Set.mem_singleton_iff]
      using ConnectedComponents.coe_eq_coe'.1 h

theorem chartComponentEquiv_apply {T : (base K).Etale} (a : ChartSections K T) :
    chartComponentEquiv K T a = ConnectedComponents.mk (sectionPoint K a) := rfl

theorem chartComponentEquiv_natural {T U : (base K).Etale} (g : T ⟶ U)
    (a : ChartSections K T) :
    chartComponentEquiv K U ⟨a.1, a.2 ≫ g⟩ =
      g.left.continuous.connectedComponentsMap (chartComponentEquiv K T a) := by
  rw [chartComponentEquiv_apply, chartComponentEquiv_apply, Continuous.connectedComponentsMap_mk]
  rfl

abbrev restrictedYoneda (T : (base K).Etale) : (Discrete I)ᵒᵖ ⥤ Type u :=
  (inclusion K).op ⋙ yoneda.obj T

def chartCofan (T : (base K).Etale) :
    Cofan (fun a : ChartSections K T ↦ yoneda.obj (Discrete.mk a.1)) :=
  Cofan.mk (restrictedYoneda K T) (fun a ↦ yonedaEquiv.symm a.2)

set_option backward.isDefEq.respectTransparency false in
def chartCofan_isColimit (T : (base K).Etale) : IsColimit (chartCofan K T) :=
  SplitHypercoverResolution.isColimitOfBijective _ (fun V ↦ by
    constructor
    · rintro ⟨⟨i, f⟩, a⟩ ⟨⟨j, g⟩, b⟩ h
      obtain rfl : i = V.unop.as := (Discrete.eq_of_hom a).symm
      obtain rfl : j = V.unop.as := (Discrete.eq_of_hom b).symm
      change V.unop ⟶ V.unop at a b
      obtain rfl : a = 𝟙 V.unop := Subsingleton.elim _ _
      obtain rfl : b = 𝟙 V.unop := Subsingleton.elim _ _
      change (inclusion K).map (𝟙 V.unop) ≫ f = (inclusion K).map (𝟙 V.unop) ≫ g at h
      have he : (inclusion K).map (𝟙 V.unop) = 𝟙 ((inclusion K).obj V.unop) :=
        (inclusion K).map_id V.unop
      obtain rfl : f = g := (Category.id_comp f).symm.trans
        (((congrArg (· ≫ f) he).symm.trans (h.trans (congrArg (· ≫ g) he))).trans
          (Category.id_comp g))
      rfl
    · intro f
      refine ⟨⟨⟨V.unop.as, f⟩, 𝟙 V.unop⟩, ?_⟩
      change (inclusion K).map (𝟙 V.unop) ≫ f = f
      exact (congrArg (· ≫ f) ((inclusion K).map_id V.unop)).trans (Category.id_comp f))

def chartPresentation (T : (base K).Etale) :
    restrictedYoneda K T ≅ ∐ fun a : ChartSections K T ↦ yoneda.obj (Discrete.mk a.1) :=
  (chartCofan_isColimit K T).coconePointUniqueUpToIso (colimit.isColimit _)

def componentCocone (T : (base K).Etale) : Cocone (restrictedYoneda K T) :=
  ChartComponentCocone.cocone (chartPresentation K T) (chartComponentEquiv K T).symm

def componentCocone_isColimit (T : (base K).Etale) : IsColimit (componentCocone K T) :=
  ChartComponentCocone.isColimit (chartPresentation K T) (chartComponentEquiv K T).symm

set_option backward.isDefEq.respectTransparency false in
theorem componentCocone_apply (T : (base K).Etale) (V : (Discrete I)ᵒᵖ)
    (f : (inclusion K).obj V.unop ⟶ T) :
    (componentCocone K T).ι.app V f = chartComponentEquiv K T ⟨V.unop.as, f⟩ := by
  let a : ChartSections K T := ⟨V.unop.as, f⟩
  have inj : Sigma.ι (fun a : ChartSections K T ↦ yoneda.obj (Discrete.mk a.1)) a ≫
      (chartPresentation K T).inv = (chartCofan K T).inj a :=
    (chartCofan_isColimit K T).comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) ⟨a⟩
  have h := ChartComponentCocone.onChart (chartPresentation K T) (chartComponentEquiv K T).symm a
  rw [inj] at h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h V) (𝟙 V.unop)
  change (componentCocone K T).ι.app V ((inclusion K).map (𝟙 V.unop) ≫ f) =
    chartComponentEquiv K T a at e
  have he : (inclusion K).map (𝟙 V.unop) ≫ f = f :=
    (congrArg (· ≫ f) ((inclusion K).map_id V.unop)).trans (Category.id_comp f)
  exact (congrArg ((componentCocone K T).ι.app V) he).symm.trans e

theorem componentCocone_natural {T U : (base K).Etale} (g : T ⟶ U) :
    whiskerLeft (inclusion K).op (yoneda.map g) ≫ (componentCocone K U).ι =
      (componentCocone K T).ι ≫ (Functor.const _).map
        (TypeCat.ofHom g.left.continuous.connectedComponentsMap) := by
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro f
  change (componentCocone K U).ι.app V (f ≫ g) =
    g.left.continuous.connectedComponentsMap ((componentCocone K T).ι.app V f)
  rw [componentCocone_apply, componentCocone_apply]
  exact chartComponentEquiv_natural K g ⟨V.unop.as, f⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
