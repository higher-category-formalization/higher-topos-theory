module

public import HigherToposTheory.Chapter7.HeytingDimension
public import Mathlib.Order.Category.HeytAlg
public import Mathlib.Order.PrimeSeparator
public import Mathlib.Topology.Spectral.Hom

/-!
# The duality between sober Heyting spaces and Heyting algebras (HTT Remark 7.2.4.1)

HTT Remark `7.2.4.1` (April 9, 2017,
[PDF p. 760](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=760), printed p. 742) says that
compact opens and prime-filter spectra give a duality between the category of sober Heyting spaces
and the category of Heyting algebras. `HigherToposTheory.Chapter7.HeytingDimension` constructs both
object assignments and the two recovery maps `HeytingSpectrum.compactOpensOrderIso` and
`HeytingSpectrum.soberHeytingHomeoSpectrum`. This module adds the action on morphisms, naturality
of the recovery maps and the resulting equivalence of categories (Hub #5639, #6250).

## Morphism convention

The remark does not say which maps of sober Heyting spaces are the morphisms. The morphisms of
Heyting algebras are the homomorphisms (Mathlib's `HeytingHom` and `HeytAlg`), so a duality forces
the following class, which we take as the definition: `IsHeytingMap f` says that `f` is continuous,
that preimages of compact opens are compact, and that preimage commutes with the Heyting
implication `U ⇨ V = interior (V ∪ Uᶜ)` of compact opens. The condition is not automatic for
spectral maps; see `Examples/HeytingDuality.lean`.

## Main declarations

- `IsHeytingMap`, with `IsHeytingMap.id`, `IsHeytingMap.comp` and `Homeomorph.isHeytingMap`.
- `CompactOpens.comap`: inverse image along a Heyting map as a `HeytingHom`.
- `HeytingSpectrum.comap`: contraction of prime filters along a `HeytingHom`, a Heyting map with
  `comap h ⁻¹' basicOpen a = basicOpen (h a)`.
- `HeytingSpectrum.comap_comap_nhdsFilter` and `HeytingSpectrum.comap_comap_compactOpensOrderIso`:
  naturality of the two recovery maps.
- `SoberHeytingSpace`: the category of sober Heyting spaces and Heyting maps.
- `SoberHeytingSpace.compactOpensFunctor`, `SoberHeytingSpace.spectrumFunctor` and
  `SoberHeytingSpace.heytingDuality : SoberHeytingSpace.{u} ≌ HeytAlg.{u}ᵒᵖ`, whose unit and counit
  components are the two existing recovery maps.
- `HeytingSpectrum.exists_primeFilter_of_disjoint`: prime-filter separation of a filter from an
  ideal.
- `mem_interior_union_compl_iff_forall_specializes`: in a sober Heyting space, a point lies in
  `U ⇨ V` if and only if every generization of it that lies in `U` lies in `V`.
- `isHeytingMap_iff_forall_specializes_lift`: a spectral map of sober Heyting spaces is a Heyting
  map if and only if every generization of `f x` is the image of a generization of `x`.
-/

public section

open TopologicalSpace Topology CategoryTheory

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Heyting maps -/

/-- A map `f : X → Y` is a *Heyting map* if it is continuous, preimages of compact opens are
compact, and preimage commutes with the implication `U ⇨ V = interior (V ∪ Uᶜ)` of compact opens.
For Heyting spaces these are the maps whose inverse image is a homomorphism of Heyting algebras on
compact opens (`CompactOpens.comap`); they are the morphisms in the duality of HTT Remark
`7.2.4.1`. -/
structure IsHeytingMap {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop extends IsSpectralMap f where
  /-- Preimage commutes with the Heyting implication of compact opens. -/
  preimage_interior_union_compl : ∀ ⦃U V : Set Y⦄, IsOpen U → IsCompact U → IsOpen V →
    IsCompact V → f ⁻¹' interior (V ∪ Uᶜ) = interior (f ⁻¹' V ∪ (f ⁻¹' U)ᶜ)

/-- For a continuous map, the preimage of an implication is contained in the implication of the
preimages. Only the reverse inclusion is a condition on the map. -/
theorem preimage_interior_union_compl_subset {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (U V : Set Y) :
    f ⁻¹' interior (V ∪ Uᶜ) ⊆ interior (f ⁻¹' V ∪ (f ⁻¹' U)ᶜ) :=
  interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage hf)

/-- A spectral map is a Heyting map as soon as the implication of the preimages is contained in
the preimage of the implication. -/
theorem _root_.IsSpectralMap.isHeytingMap_of_subset {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsSpectralMap f)
    (h : ∀ ⦃U V : Set Y⦄, IsOpen U → IsCompact U → IsOpen V → IsCompact V →
      interior (f ⁻¹' V ∪ (f ⁻¹' U)ᶜ) ⊆ f ⁻¹' interior (V ∪ Uᶜ)) :
    IsHeytingMap f where
  toIsSpectralMap := hf
  preimage_interior_union_compl U V hUo hUc hVo hVc :=
    (preimage_interior_union_compl_subset hf.toContinuous U V).antisymm (h hUo hUc hVo hVc)

/-- The identity is a Heyting map. -/
theorem IsHeytingMap.id {X : Type u} [TopologicalSpace X] : IsHeytingMap (id : X → X) where
  toIsSpectralMap := isSpectralMap_id
  preimage_interior_union_compl _ _ _ _ _ _ := rfl

/-- Heyting maps are closed under composition. -/
theorem IsHeytingMap.comp {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Z} {f : X → Y} (hg : IsHeytingMap g)
    (hf : IsHeytingMap f) : IsHeytingMap (g ∘ f) where
  toIsSpectralMap := hg.toIsSpectralMap.comp hf.toIsSpectralMap
  preimage_interior_union_compl U V hUo hUc hVo hVc := by
    rw [Set.preimage_comp, hg.preimage_interior_union_compl hUo hUc hVo hVc,
      hf.preimage_interior_union_compl (hUo.preimage hg.continuous)
        (hg.isCompact_preimage_of_isOpen hUo hUc) (hVo.preimage hg.continuous)
        (hg.isCompact_preimage_of_isOpen hVo hVc)]
    rfl

/-- Every homeomorphism is a Heyting map. -/
theorem _root_.Homeomorph.isHeytingMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsHeytingMap e where
  toContinuous := e.continuous
  isCompact_preimage_of_isOpen s _ hs := by
    rw [← e.image_symm]
    exact hs.image e.symm.continuous
  preimage_interior_union_compl U V _ _ _ _ := by
    rw [e.preimage_interior]
    rfl

/-! ### Inverse image on compact opens -/

namespace CompactOpens

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- **HTT Remark 7.2.4.1 (compact opens on morphisms).** Inverse image along a Heyting map is a
homomorphism of Heyting algebras on compact opens. -/
@[expose]
def comap [IsHeytingSpace X] [IsHeytingSpace Y] {f : X → Y} (hf : IsHeytingMap f) :
    HeytingHom (CompactOpens Y) (CompactOpens X) where
  toFun U := ⟨f ⁻¹' (U : Set Y), U.isOpen.preimage hf.continuous,
    hf.isCompact_preimage_of_isOpen U.isOpen U.isCompact⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' U V := CompactOpens.ext
    (hf.preimage_interior_union_compl U.isOpen U.isCompact V.isOpen V.isCompact)

@[simp]
theorem coe_comap [IsHeytingSpace X] [IsHeytingSpace Y] {f : X → Y} (hf : IsHeytingMap f)
    (U : CompactOpens Y) : (comap hf U : Set X) = f ⁻¹' (U : Set Y) :=
  rfl

theorem mem_comap [IsHeytingSpace X] [IsHeytingSpace Y] {f : X → Y} (hf : IsHeytingMap f)
    (U : CompactOpens Y) (x : X) : x ∈ comap hf U ↔ f x ∈ U :=
  Iff.rfl

theorem comap_id [IsHeytingSpace X] :
    comap (IsHeytingMap.id (X := X)) = HeytingHom.id (CompactOpens X) :=
  rfl

theorem comap_comp [IsHeytingSpace X] [IsHeytingSpace Y] [IsHeytingSpace Z] {g : Y → Z}
    {f : X → Y} (hg : IsHeytingMap g) (hf : IsHeytingMap f) :
    comap (hg.comp hf) = (comap hf).comp (comap hg) :=
  rfl

/-- The implication of compact opens, as a set. -/
theorem coe_himp [IsHeytingSpace X] (U V : CompactOpens X) :
    ((U ⇨ V : CompactOpens X) : Set X) = interior ((V : Set X) ∪ (U : Set X)ᶜ) :=
  rfl

/-- A spectral map whose inverse image preserves the implication of compact opens is a Heyting
map. Together with `CompactOpens.comap` this says that the Heyting maps of Heyting spaces are
exactly the spectral maps inducing a homomorphism of Heyting algebras. -/
theorem _root_.IsSpectralMap.isHeytingMap_of_map_himp [IsHeytingSpace X]
    [IsHeytingSpace Y] {f : X → Y} (hf : IsSpectralMap f)
    (h : ∀ U V : CompactOpens Y,
      f ⁻¹' ((U ⇨ V : CompactOpens Y) : Set Y) =
        interior (f ⁻¹' (V : Set Y) ∪ (f ⁻¹' (U : Set Y))ᶜ)) :
    IsHeytingMap f where
  toIsSpectralMap := hf
  preimage_interior_union_compl U V hUo hUc hVo hVc := h ⟨U, hUo, hUc⟩ ⟨V, hVo, hVc⟩

end CompactOpens

/-! ### Contraction of prime filters -/

namespace HeytingSpectrum

variable {L : Type u} {M : Type v} {N : Type w} [HeytingAlgebra L] [HeytingAlgebra M]
  [HeytingAlgebra N]

/-- **HTT Remark 7.2.4.1 (spectra on morphisms).** A homomorphism `h : L → M` of Heyting algebras
sends a prime filter `F` of `M` to the prime filter `h ⁻¹ F` of `L`. -/
@[expose]
def comap (h : HeytingHom L M) (F : HeytingSpectrum M) : HeytingSpectrum L where
  carrier := { a | h a ∈ F }
  top_mem' := by
    change h ⊤ ∈ F
    rw [map_top]
    exact F.top_mem
  not_bot_mem' := by
    change h ⊥ ∉ F
    rw [map_bot]
    exact F.not_bot_mem
  upward_closed' _ _ ha hab := F.upward_closed ha (OrderHomClass.mono h hab)
  inf_mem' a b ha hb := by
    change h (a ⊓ b) ∈ F
    rw [map_inf]
    exact F.inf_mem ha hb
  sup_mem' a b hab := by
    change h (a ⊔ b) ∈ F at hab
    rw [map_sup] at hab
    exact F.sup_mem hab

@[simp]
theorem mem_comap (h : HeytingHom L M) (F : HeytingSpectrum M) (a : L) :
    a ∈ comap h F ↔ h a ∈ F :=
  Iff.rfl

/-- The preimage of the basic open `D(a)` under contraction along `h` is `D(h a)`. -/
theorem comap_preimage_basicOpen (h : HeytingHom L M) (a : L) :
    comap h ⁻¹' basicOpen a = basicOpen (h a) :=
  rfl

theorem continuous_comap (h : HeytingHom L M) : Continuous (comap h) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨a, rfl⟩
  exact isOpen_basicOpen (h a)

/-- Contraction of prime filters along a homomorphism of Heyting algebras is a Heyting map. -/
theorem isHeytingMap_comap (h : HeytingHom L M) : IsHeytingMap (comap h) where
  toContinuous := continuous_comap h
  isCompact_preimage_of_isOpen s hso hsc := by
    obtain ⟨a, rfl⟩ := exists_eq_basicOpen_of_isOpen_isCompact hso hsc
    exact isCompact_basicOpen (h a)
  preimage_interior_union_compl U V hUo hUc hVo hVc := by
    obtain ⟨a, rfl⟩ := exists_eq_basicOpen_of_isOpen_isCompact hUo hUc
    obtain ⟨b, rfl⟩ := exists_eq_basicOpen_of_isOpen_isCompact hVo hVc
    rw [interior_basicOpen_union_compl, comap_preimage_basicOpen, comap_preimage_basicOpen,
      comap_preimage_basicOpen, interior_basicOpen_union_compl, map_himp]

theorem comap_id (F : HeytingSpectrum L) : comap (HeytingHom.id L) F = F :=
  rfl

theorem comap_comp (g : HeytingHom M N) (h : HeytingHom L M) (F : HeytingSpectrum N) :
    comap (g.comp h) F = comap h (comap g F) :=
  rfl

@[simp]
theorem soberHeytingHomeoSpectrum_apply (X : Type u) [TopologicalSpace X] [IsHeytingSpace X]
    [QuasiSober X] [T0Space X] (x : X) : soberHeytingHomeoSpectrum X x = nhdsFilter x :=
  rfl

theorem mem_nhdsFilter {X : Type u} [TopologicalSpace X] [IsHeytingSpace X] (x : X)
    (U : CompactOpens X) : U ∈ nhdsFilter x ↔ x ∈ U :=
  Iff.rfl

/-- **Naturality of the spatial recovery map.** For a Heyting map `f`, the neighbourhood prime
filter of `f x` is the contraction of the neighbourhood prime filter of `x` along inverse image. -/
theorem comap_comap_nhdsFilter {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [IsHeytingSpace X] [IsHeytingSpace Y] {f : X → Y} (hf : IsHeytingMap f) (x : X) :
    comap (CompactOpens.comap hf) (nhdsFilter x) = nhdsFilter (f x) :=
  rfl

@[simp]
theorem coe_compactOpensOrderIso (a : L) :
    (compactOpensOrderIso L a : Set (HeytingSpectrum L)) = basicOpen a :=
  rfl

/-- **Naturality of the algebraic recovery map.** For a homomorphism `h : L → M`, inverse image
along the contraction map sends the compact open `D(a)` to `D(h a)`. -/
theorem comap_comap_compactOpensOrderIso {L M : Type u} [HeytingAlgebra L] [HeytingAlgebra M]
    (h : HeytingHom L M) (a : L) :
    CompactOpens.comap (isHeytingMap_comap h) (compactOpensOrderIso L a) =
      compactOpensOrderIso M (h a) :=
  rfl

/-- The algebraic recovery map as a homomorphism of Heyting algebras. -/
@[expose]
def compactOpensHeytingHom (L : Type u) [HeytingAlgebra L] :
    HeytingHom L (CompactOpens (HeytingSpectrum L)) :=
  (compactOpensOrderIso L : HeytingHom L (CompactOpens (HeytingSpectrum L)))

@[simp]
theorem compactOpensHeytingHom_apply (a : L) :
    compactOpensHeytingHom L a = compactOpensOrderIso L a :=
  rfl

/-- **Prime-filter separation of a filter from an ideal.** If `S` is a filter of a Heyting algebra
and `I` is an ideal disjoint from it, then some prime filter contains `S` and misses `I`. -/
theorem exists_primeFilter_of_disjoint {S I : Set L} (hTop : ⊤ ∈ S)
    (hUp : ∀ ⦃a b : L⦄, a ∈ S → a ≤ b → b ∈ S) (hInf : ∀ ⦃a b : L⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S)
    (hBot : ⊥ ∈ I) (hDown : ∀ ⦃a b : L⦄, b ∈ I → a ≤ b → a ∈ I)
    (hSup : ∀ ⦃a b : L⦄, a ∈ I → b ∈ I → a ⊔ b ∈ I) (hDisj : ∀ a ∈ S, a ∉ I) :
    ∃ P : HeytingSpectrum L, (∀ a ∈ S, a ∈ P) ∧ ∀ a ∈ I, a ∉ P := by
  have hS : Order.IsPFilter S :=
    Order.IsPFilter.of_def ⟨⊤, hTop⟩
      (fun a ha b hb ↦ ⟨a ⊓ b, hInf ha hb, inf_le_left, inf_le_right⟩)
      (fun hab ha ↦ hUp ha hab)
  have hI : Order.IsIdeal I :=
    ⟨fun _ _ hab hb ↦ hDown hb hab, ⟨⊥, hBot⟩,
      fun a ha b hb ↦ ⟨a ⊔ b, hSup ha hb, le_sup_left, le_sup_right⟩⟩
  have hFI : Disjoint (hS.toPFilter : Set L) (hI.toIdeal : Set L) := by
    rw [Set.disjoint_left]
    exact fun a ha ↦ hDisj a ha
  obtain ⟨J, hJ, hIJ, hSJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hFI
  rw [Set.disjoint_left] at hSJ
  refine ⟨{ carrier := { a | a ∉ J }
            top_mem' := hSJ hTop
            not_bot_mem' := fun h ↦ h J.bot_mem
            upward_closed' := fun _ _ ha hab hb ↦ ha (J.lower hab hb)
            inf_mem' := fun _ _ ha hb hab ↦ (hJ.mem_or_mem hab).elim ha hb
            sup_mem' := fun a b hab ↦ by
              by_contra hNot
              have ha : a ∈ J := by
                by_contra h
                exact hNot (Or.inl h)
              have hb : b ∈ J := by
                by_contra h
                exact hNot (Or.inr h)
              exact hab (Order.Ideal.sup_mem ha hb) }, fun a ha ↦ hSJ ha,
    fun a ha hP ↦ hP (hIJ ha)⟩

end HeytingSpectrum

/-! ### The category of sober Heyting spaces -/

/-- **HTT Remark 7.2.4.1.** A sober Heyting space: a Heyting space in which every irreducible
closed subset has a unique generic point (`QuasiSober` and `T0Space`). The morphisms of the
category are the Heyting maps. -/
structure SoberHeytingSpace : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [isHeytingSpace : IsHeytingSpace carrier]
  [quasiSober : QuasiSober carrier]
  [t0Space : T0Space carrier]

namespace SoberHeytingSpace

attribute [instance] topologicalSpace isHeytingSpace quasiSober t0Space

instance : CoeSort SoberHeytingSpace.{u} (Type u) :=
  ⟨carrier⟩

/-- The sober Heyting space on a type carrying the required structure. -/
abbrev of (X : Type u) [TopologicalSpace X] [IsHeytingSpace X] [QuasiSober X] [T0Space X] :
    SoberHeytingSpace.{u} :=
  ⟨X⟩

/-- A morphism of sober Heyting spaces is a Heyting map. -/
@[ext]
structure Hom (X Y : SoberHeytingSpace.{u}) where
  /-- The underlying map. -/
  toFun : X → Y
  /-- The underlying map is a Heyting map. -/
  isHeytingMap : IsHeytingMap toFun

instance : Category SoberHeytingSpace.{u} where
  Hom X Y := Hom X Y
  id _ := ⟨id, IsHeytingMap.id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.isHeytingMap.comp f.isHeytingMap⟩

@[ext]
theorem hom_ext {X Y : SoberHeytingSpace.{u}} {f g : X ⟶ Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g :=
  Hom.ext (funext h)

@[simp]
theorem id_toFun (X : SoberHeytingSpace.{u}) : (𝟙 X : X ⟶ X).toFun = id :=
  rfl

@[simp]
theorem comp_toFun {X Y Z : SoberHeytingSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun :=
  rfl

/-- A homeomorphism of sober Heyting spaces is an isomorphism in `SoberHeytingSpace`. -/
@[expose]
def isoOfHomeomorph {X Y : SoberHeytingSpace.{u}} (e : X ≃ₜ Y) : X ≅ Y where
  hom := ⟨e, e.isHeytingMap⟩
  inv := ⟨e.symm, e.symm.isHeytingMap⟩
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

/-- **HTT Remark 7.2.4.1.** The functor sending a sober Heyting space to its Heyting algebra of
compact opens and a Heyting map to inverse image. -/
@[expose]
def compactOpensFunctor : SoberHeytingSpace.{u} ⥤ HeytAlg.{u}ᵒᵖ where
  obj X := Opposite.op (HeytAlg.of (CompactOpens X))
  map f := (HeytAlg.ofHom (CompactOpens.comap f.isHeytingMap)).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **HTT Remark 7.2.4.1.** The functor sending a Heyting algebra to its prime-filter spectrum and
a homomorphism to contraction of prime filters. -/
@[expose]
def spectrumFunctor : HeytAlg.{u}ᵒᵖ ⥤ SoberHeytingSpace.{u} where
  obj L := of (HeytingSpectrum L.unop)
  map h := ⟨HeytingSpectrum.comap h.unop.hom, HeytingSpectrum.isHeytingMap_comap h.unop.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unit of the duality: the spatial recovery homeomorphisms `X ≃ₜ Spec (CompactOpens X)` are
natural in Heyting maps. -/
@[expose]
def unitIso : 𝟭 SoberHeytingSpace.{u} ≅ compactOpensFunctor ⋙ spectrumFunctor :=
  NatIso.ofComponents
    (fun X ↦ isoOfHomeomorph (X := X) (Y := of (HeytingSpectrum (CompactOpens X)))
      (HeytingSpectrum.soberHeytingHomeoSpectrum X))
    (fun _ ↦ rfl)

/-- The counit of the duality: the algebraic recovery isomorphisms `L ≃o CompactOpens (Spec L)`
are natural in homomorphisms of Heyting algebras. -/
@[expose]
def counitIso : spectrumFunctor ⋙ compactOpensFunctor ≅ 𝟭 HeytAlg.{u}ᵒᵖ :=
  NatIso.ofComponents
    (fun L ↦ (HeytAlg.Iso.mk (α := L.unop)
      (β := HeytAlg.of (CompactOpens (HeytingSpectrum L.unop)))
      (HeytingSpectrum.compactOpensOrderIso L.unop)).op)
    (fun _ ↦ rfl)

/-- **HTT Remark 7.2.4.1 (the duality).** The category of sober Heyting spaces and Heyting maps is
equivalent to the opposite of the category of Heyting algebras. The functor takes compact opens,
the inverse takes prime-filter spectra, and the unit and counit are the recovery maps
`HeytingSpectrum.soberHeytingHomeoSpectrum` and `HeytingSpectrum.compactOpensOrderIso`. -/
@[expose]
def heytingDuality : SoberHeytingSpace.{u} ≌ HeytAlg.{u}ᵒᵖ where
  functor := compactOpensFunctor
  inverse := spectrumFunctor
  unitIso := unitIso
  counitIso := counitIso
  functor_unitIso_comp X := by
    apply Quiver.Hom.unop_inj
    ext U
    exact CompactOpens.ext rfl

theorem heytingDuality_unit_app_toFun (X : SoberHeytingSpace.{u}) (x : X) :
    (heytingDuality.unit.app X).toFun x = HeytingSpectrum.nhdsFilter x :=
  rfl

theorem heytingDuality_counit_app_unop (L : HeytAlg.{u}ᵒᵖ) (a : L.unop) :
    (heytingDuality.counit.app L).unop a = HeytingSpectrum.compactOpensOrderIso L.unop a :=
  rfl

end SoberHeytingSpace

/-! ### Heyting maps and lifting of generizations -/

section Generization

variable {X : Type u} [TopologicalSpace X] [IsHeytingSpace X]

/-- In a Heyting space, specialization is detected by compact opens. -/
theorem specializes_iff_forall_compactOpens {x y : X} :
    x ⤳ y ↔ ∀ U : CompactOpens X, y ∈ U → x ∈ U := by
  rw [specializes_iff_forall_open]
  refine ⟨fun h U hy ↦ h U U.isOpen hy, fun h s hs hy ↦ ?_⟩
  obtain ⟨U, ⟨hUo, hUc⟩, hyU, hUs⟩ :=
    (IsHeytingSpace.isTopologicalBasis_compactOpen (X := X)).isOpen_iff.mp hs y hy
  exact hUs (h ⟨U, hUo, hUc⟩ hyU)

/-- **Points of a sober Heyting space from a filter and an ideal of compact opens.** If `S` is a
filter of compact opens and `I` is an ideal disjoint from it, then some point lies in every member
of `S` and in no member of `I`. -/
theorem exists_point_of_disjoint [QuasiSober X] [T0Space X] {S I : Set (CompactOpens X)}
    (hTop : ⊤ ∈ S) (hUp : ∀ ⦃a b : CompactOpens X⦄, a ∈ S → a ≤ b → b ∈ S)
    (hInf : ∀ ⦃a b : CompactOpens X⦄, a ∈ S → b ∈ S → a ⊓ b ∈ S)
    (hBot : ⊥ ∈ I) (hDown : ∀ ⦃a b : CompactOpens X⦄, b ∈ I → a ≤ b → a ∈ I)
    (hSup : ∀ ⦃a b : CompactOpens X⦄, a ∈ I → b ∈ I → a ⊔ b ∈ I) (hDisj : ∀ a ∈ S, a ∉ I) :
    ∃ z : X, (∀ U ∈ S, z ∈ U) ∧ ∀ U ∈ I, z ∉ U := by
  obtain ⟨P, hSP, hIP⟩ :=
    HeytingSpectrum.exists_primeFilter_of_disjoint hTop hUp hInf hBot hDown hSup hDisj
  obtain ⟨z, rfl⟩ := (HeytingSpectrum.soberHeytingHomeoSpectrum X).surjective P
  exact ⟨z, hSP, hIP⟩

/-- **Pointwise description of the implication.** In a sober Heyting space, a point `y` lies in
`U ⇨ V = interior (V ∪ Uᶜ)` for compact opens `U`, `V` if and only if every generization of `y`
that lies in `U` lies in `V`. -/
theorem mem_interior_union_compl_iff_forall_specializes [QuasiSober X] [T0Space X] {U V : Set X}
    (hUo : IsOpen U) (hUc : IsCompact U) (hVo : IsOpen V) (hVc : IsCompact V) (y : X) :
    y ∈ interior (V ∪ Uᶜ) ↔ ∀ z : X, z ⤳ y → z ∈ U → z ∈ V := by
  constructor
  · intro hy z hz hzU
    rcases interior_subset (hz.mem_open isOpen_interior hy) with hzV | hzU'
    · exact hzV
    · exact (hzU' hzU).elim
  · intro h
    by_contra hy
    let U' : CompactOpens X := ⟨U, hUo, hUc⟩
    let V' : CompactOpens X := ⟨V, hVo, hVc⟩
    obtain ⟨z, hzS, hzI⟩ := exists_point_of_disjoint
      (S := { W : CompactOpens X | ∃ N : CompactOpens X, y ∈ N ∧ N ⊓ U' ≤ W })
      (I := { W : CompactOpens X | W ≤ V' })
      ⟨⊤, trivial, le_top⟩
      (fun _ _ ⟨N, hyN, hN⟩ hab ↦ ⟨N, hyN, hN.trans hab⟩)
      (fun _ _ ⟨N, hyN, hN⟩ ⟨N', hyN', hN'⟩ ↦ ⟨N ⊓ N', ⟨hyN, hyN'⟩,
        le_inf (le_trans (inf_le_inf_right _ inf_le_left) hN)
          (le_trans (inf_le_inf_right _ inf_le_right) hN')⟩)
      (show ⊥ ≤ V' from bot_le) (fun _ _ hb hab ↦ show _ ≤ V' from hab.trans hb)
      (fun _ _ ha hb ↦ show _ ≤ V' from sup_le ha hb)
      (by
        rintro W ⟨N, hyN, hN⟩ hW
        have hLe : N ≤ U' ⇨ V' := le_himp_iff.mpr (hN.trans hW)
        exact hy (hLe hyN))
    have hzy : z ⤳ y :=
      specializes_iff_forall_compactOpens.mpr fun N hyN ↦
        (hzS (N ⊓ U') ⟨N, hyN, le_rfl⟩).1
    have hzU : z ∈ U := (hzS (⊤ ⊓ U') ⟨⊤, trivial, le_rfl⟩).2
    exact hzI V' (show V' ≤ V' from le_rfl) (h z hzy hzU)

end Generization

/-- **Heyting maps lift generizations.** If `f : X → Y` is a Heyting map from a sober Heyting space
to a T₀ Heyting space, then every generization `y` of `f x` is the image of a generization of
`x`. -/
theorem IsHeytingMap.exists_specializes_lift {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [IsHeytingSpace X] [QuasiSober X] [T0Space X] [IsHeytingSpace Y]
    [T0Space Y] {f : X → Y} (hf : IsHeytingMap f) {x : X} {y : Y} (hy : y ⤳ f x) :
    ∃ x' : X, x' ⤳ x ∧ f x' = y := by
  let h := CompactOpens.comap hf
  obtain ⟨z, hzS, hzI⟩ := exists_point_of_disjoint
    (S := { W : CompactOpens X | ∃ (p : CompactOpens X) (a : CompactOpens Y),
      x ∈ p ∧ y ∈ a ∧ p ⊓ h a ≤ W })
    (I := { W : CompactOpens X | ∃ c : CompactOpens Y, y ∉ c ∧ W ≤ h c })
    ⟨⊤, ⊤, trivial, trivial, le_top⟩
    (fun _ _ ⟨p, a, hxp, hya, hpa⟩ hab ↦ ⟨p, a, hxp, hya, hpa.trans hab⟩)
    (fun _ _ ⟨p, a, hxp, hya, hpa⟩ ⟨p', a', hxp', hya', hpa'⟩ ↦
      ⟨p ⊓ p', a ⊓ a', ⟨hxp, hxp'⟩, ⟨hya, hya'⟩, by
        rw [map_inf]
        exact le_inf (le_trans (inf_le_inf inf_le_left inf_le_left) hpa)
          (le_trans (inf_le_inf inf_le_right inf_le_right) hpa')⟩)
    ⟨⊥, fun hy' ↦ hy', bot_le⟩
    (fun _ _ ⟨c, hyc, hc⟩ hab ↦ ⟨c, hyc, hab.trans hc⟩)
    (fun _ _ ⟨c, hyc, hc⟩ ⟨c', hyc', hc'⟩ ↦ ⟨c ⊔ c', fun hy' ↦ hy'.elim hyc hyc', by
      rw [map_sup]
      exact sup_le_sup hc hc'⟩)
    (by
      rintro W ⟨p, a, hxp, hya, hpa⟩ ⟨c, hyc, hc⟩
      have hLe : p ≤ h (a ⇨ c) := by
        rw [map_himp]
        exact le_himp_iff.mpr (hpa.trans hc)
      have hfx : f x ∈ (a ⇨ c : CompactOpens Y) := hLe hxp
      have hyac : y ∈ (a ⇨ c : CompactOpens Y) := hy.mem_open (a ⇨ c).isOpen hfx
      have hInf : (a ⇨ c) ⊓ a ≤ c := himp_inf_le
      exact hyc (hInf ⟨hyac, hya⟩))
  refine ⟨z, specializes_iff_forall_compactOpens.mpr fun p hxp ↦ ?_, ?_⟩
  · exact (hzS (p ⊓ h ⊤) ⟨p, ⊤, hxp, trivial, le_rfl⟩).1
  · apply T0Space.t0
    apply (specializes_iff_forall_compactOpens.mpr ?_).antisymm
      (specializes_iff_forall_compactOpens.mpr ?_)
    · intro a hya
      exact (hzS (⊤ ⊓ h a) ⟨⊤, a, trivial, hya, le_rfl⟩).2
    · intro c hzc
      by_contra hyc
      exact hzI (h c) ⟨c, hyc, le_rfl⟩ hzc

/-- **Topological description of the morphisms of the duality.** A spectral map `f : X → Y` of
sober Heyting spaces is a Heyting map if and only if every generization of `f x` is the image of a
generization of `x`. -/
theorem isHeytingMap_iff_forall_specializes_lift {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [IsHeytingSpace X] [QuasiSober X] [T0Space X] [IsHeytingSpace Y]
    [QuasiSober Y] [T0Space Y] {f : X → Y} (hf : IsSpectralMap f) :
    IsHeytingMap f ↔ ∀ (x : X) (y : Y), y ⤳ f x → ∃ x' : X, x' ⤳ x ∧ f x' = y := by
  refine ⟨fun h _ _ hy ↦ h.exists_specializes_lift hy, fun h ↦ ?_⟩
  refine hf.isHeytingMap_of_subset fun U V hUo hUc hVo hVc x hx ↦ ?_
  rw [Set.mem_preimage,
    mem_interior_union_compl_iff_forall_specializes hUo hUc hVo hVc]
  intro z hz hzU
  obtain ⟨x', hx', rfl⟩ := h x z hz
  rcases interior_subset (hx'.mem_open isOpen_interior hx) with hV | hU
  · exact hV
  · exact (hU hzU).elim

end

end HigherToposTheory
