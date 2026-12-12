using Intval2Lean, Test

if Sys.islinux() && !isnothing(Sys.which("python3")) &&
        success(`python3 -c "import sys; sys.exit(sys.version_info < (3,11))"`)
    @testset "checkpointed Julia verification requires its complete stage" begin
        mktempdir() do root
            files = write_convolution_product(joinpath(root,"case with spaces"),fill((1,2),1,1),
                fill(3,1,1),fill((3,6),1,1);name="Checkpoint")
            # Verify the source default, then simulate an older row module
            # whose heartbeat allowance must come from the runner itself.
            option = "set_option maxHeartbeats 4000000"
            row = joinpath(files.directory,"Intval2LeanCase_CheckpointCoreRowGroup1.lean")
            row_source = read(row,String)
            @test occursin(option,row_source)
            @test occursin(option,read(joinpath(files.directory,files.root*".lean"),String))
            write(row,replace(row_source,option=>""),"""
                run_cmd
                  unless Lean.maxHeartbeats.get (← Lean.getOptions) == 4000000 do
                    throwError "unexpected elaboration heartbeat limit"
                """)
            project = dirname(@__DIR__)
            plugin = !isnothing(Sys.which("cc")) &&
                isfile(joinpath(project,".lake","build","ir","Intval2Lean","BinaryWord.c"))
            opts = (;checkpoint=joinpath(root,"checkpoint with spaces"),project,lake=Sys.which("lake"),
                     native_word=plugin,jobs=1,memory_mib=2500,cpu_hours=0.1,wall_hours=0.1,disk_gib=1)
            @test_throws ArgumentError verify(files;replay=true)
            @test_throws ProcessFailedException verify(files;opts...,stop_after=0)
            @test verify(files;opts...)
            @test_throws ProcessFailedException verify(files;opts...,replay=true,stop_after=0)
            @test verify(files;opts...,replay=true)
            @test verify(files;opts...,replay=true,stop_after=0)
        end
    end
end
