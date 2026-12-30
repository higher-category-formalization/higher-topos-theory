module

public import HigherToposTheory.Chapter7.OpenOrbitAtomicSheaves

/-!
# A presheaf on open orbits that is not a continuous discrete `G`-set

For an open subgroup `V₀` of `G`, the subterminal presheaf `U ↦ {* | there is a map G/U ⟶ G/V₀}`
on `OpenOrbit G` is the image of the representable presheaf of `G/V₀` in the terminal presheaf.
When `V₀ ≠ G` it has a section over `G/V₀` and none over `G/G`, although `G/V₀ ⟶ G/G` covers for
the atomic topology. It is therefore not an atomic sheaf, and by
`essImage_openOrbitFixedPoints_iff` it is not the fixed-point presheaf of any continuous discrete
`G`-set.

The instance is the non-normal point stabilizer `V₀ = Stab(0)` in `S₃`. The representable presheaf
of the same orbit `S₃/Stab(0)` is an atomic sheaf, so the failure comes from passing to the image
presheaf and not from the orbit.
-/

@[expose] public section

open CategoryTheory Opposite
open HigherToposTheory.FiniteInvariantStages
open HigherToposTheory.OpenOrbitPresheaf

namespace HigherToposTheory.OpenOrbitPresheaf.AtomicExamples

universe u

section General

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The subterminal presheaf on open orbits whose value at `G/U` is a point when there is an
equivariant map `G/U ⟶ G/V₀`, and empty otherwise. -/
def mapsToPresheaf (V₀ : OpenOrbit G) : (OpenOrbit G)ᵒᵖ ⥤ Type u where
  obj U := ULift (PLift (Nonempty (U.unop ⟶ V₀)))
  map f := ↾(fun x => ⟨⟨x.down.down.map (fun h => f.unop ≫ h)⟩⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

instance (V₀ U : OpenOrbit G) : Subsingleton ((mapsToPresheaf V₀).obj (op U)) :=
  inferInstanceAs (Subsingleton (ULift (PLift (Nonempty (U ⟶ V₀)))))

/-- The presheaf has a section over `G/V₀`. -/
def mapsToPresheafSection (V₀ : OpenOrbit G) : (mapsToPresheaf V₀).obj (op V₀) :=
  ⟨⟨⟨𝟙 V₀⟩⟩⟩

/-- If `V₀ ≠ G`, the presheaf has no section over the one-point orbit `G/G`. -/
theorem isEmpty_mapsToPresheaf_top (V₀ : OpenOrbit G) {x : G} (hx : x ∉ V₀.subgroup) :
    IsEmpty ((mapsToPresheaf V₀).obj (op ⟨⊤⟩)) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨f⟩ := s.down.down
  obtain ⟨g, hg, -⟩ := OpenOrbit.exists_eq_homOfConj f
  have h := hg (g * x * g⁻¹) trivial
  have he : g⁻¹ * (g * x * g⁻¹) * g = x := by group
  rw [he] at h
  exact hx h

variable [ContinuousMul G]

/-- If `V₀ ≠ G`, the presheaf is not a sheaf for the atomic topology: its section over `G/V₀`
does not descend along the cover `G/V₀ ⟶ G/G`. -/
theorem not_isSheaf_mapsToPresheaf (V₀ : OpenOrbit G) {x : G} (hx : x ∉ V₀.subgroup) :
    ¬ Presieve.IsSheaf (atomicTopology G) (mapsToPresheaf V₀) := by
  intro hP
  obtain ⟨s, -⟩ := exists_transport_one_eq hP (W := V₀) (V := ⟨⊤⟩) (fun _ _ => trivial)
    (mapsToPresheafSection V₀) (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
  exact (isEmpty_mapsToPresheaf_top V₀ hx).false s

/-- If `V₀ ≠ G`, the presheaf is not the fixed-point presheaf of a continuous discrete `G`-set. -/
theorem not_essImage_mapsToPresheaf (V₀ : OpenOrbit G) {x : G} (hx : x ∉ V₀.subgroup) :
    ¬ (openOrbitFixedPoints G).essImage (mapsToPresheaf V₀) :=
  fun h => not_isSheaf_mapsToPresheaf V₀ hx ((essImage_openOrbitFixedPoints_iff _).mp h)

end General

section SymmetricGroup

/-- The symmetric group `S₃` with the discrete topology. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

local instance : TopologicalSpace S3 := ⊥
local instance : DiscreteTopology S3 := ⟨rfl⟩
local instance : ContinuousMul S3 := ⟨continuous_of_discreteTopology⟩

/-- The open orbit `S₃/Stab(0)` of the non-normal stabilizer of `0`. -/
def stabZero : OpenOrbit S3 where
  subgroup :=
    { carrier := {σ : S3 | σ 0 = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by
        change a (b 0) = 0
        rw [hb, ha]
      inv_mem' := fun {a} ha => by
        change a⁻¹ 0 = 0
        exact (Equiv.symm_apply_eq a).mpr ha.symm
      isOpen' := isOpen_discrete _ }

theorem swap_notMem_stabZero : (Equiv.swap 0 1 : S3) ∉ stabZero.subgroup := by
  change ¬ (Equiv.swap 0 1 : S3) 0 = 0
  decide

/-- `Stab(0)` is not normal in `S₃`, so the orbit maps out of `S₃/Stab(0)` include genuine
conjugations. -/
theorem not_normal_stabZero : ¬ stabZero.subgroup.toSubgroup.Normal := by
  intro hN
  have hmem : (Equiv.swap 1 2 : S3) ∈ stabZero.subgroup.toSubgroup :=
    show (Equiv.swap 1 2 : S3) 0 = 0 by decide
  have hconj := hN.conj_mem _ hmem (Equiv.swap 0 1 : S3)
  have hnot : ((Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ : S3)) 0 ≠ 0 := by
    decide
  exact hnot hconj

/-- The image presheaf of `S₃/Stab(0)` is not an atomic sheaf. -/
theorem not_isSheaf_mapsToPresheaf_stabZero :
    ¬ Presieve.IsSheaf (atomicTopology S3) (mapsToPresheaf stabZero) :=
  not_isSheaf_mapsToPresheaf stabZero swap_notMem_stabZero

/-- The image presheaf of `S₃/Stab(0)` is not the fixed-point presheaf of any `S₃`-set. -/
theorem not_essImage_mapsToPresheaf_stabZero :
    ¬ (openOrbitFixedPoints S3).essImage (mapsToPresheaf stabZero) :=
  not_essImage_mapsToPresheaf stabZero swap_notMem_stabZero

/-- The representable presheaf of the same orbit is the fixed-point presheaf of an `S₃`-set. -/
theorem essImage_yoneda_stabZero :
    (openOrbitFixedPoints S3).essImage (yoneda.obj stabZero) :=
  (essImage_openOrbitFixedPoints_iff _).mpr (isSheaf_yoneda_obj stabZero)

/-- `S₃`-sets as sheaves on the open orbits of `S₃`. -/
noncomputable example :
    (discreteContinuous S3).FullSubcategory ≌ Sheaf (atomicTopology S3) Type :=
  openOrbitSheafEquivalence S3

end SymmetricGroup

end HigherToposTheory.OpenOrbitPresheaf.AtomicExamples
